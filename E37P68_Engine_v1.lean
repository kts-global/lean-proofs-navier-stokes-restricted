import E37P66_Disturbed_v1

set_option autoImplicit false
set_option linter.all false

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation Jacobs.Geometry.Climb
open Jacobs.Geometry.HighSelf (em rho be dotm)
open Jacobs.Geometry.Pair (C3 pr pairv Tp)
open Jacobs.Geometry.Cyclic Jacobs.Geometry.Disturbed
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.SharpEngine

local notation "⟪" x ", " y "⟫" => inner ℂ x y

def Fj (a b : Field) (k j : Mode) : C3 := ⟪kv k, vE (a j)⟫ • vE (b (k - j))

lemma sFj {a b : Field} (sa : Summable (em a)) (sb : Summable (em b)) (k : Mode) : Summable (Fj a b k) := by
  have bound : ∀ j, ‖Fj a b k j‖ ≤ (‖kv k‖ * ∑' i, em a i) * em b (k - j) := by
    intro j
    unfold Fj
    rw [norm_smul, norm_vE]
    refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ?_) (Jacobs.Geometry.HighSelf.em_nn _ _)
    rw [norm_vE]
    exact mul_le_mul_of_nonneg_left (sa.le_tsum j fun _ _ => Jacobs.Geometry.HighSelf.em_nn _ _) (norm_nonneg _)
  exact Summable.of_norm_bounded ((sb.comp_injective (Equiv.subLeft k).injective).mul_left _) bound

lemma conv {u : Field} (hd : DivFree u) (se : Summable (em u)) (k : Mode) :
    vE (nonlin u k) = (2 * π * Complex.I) • ∑' j, Fj u u k j := by
  refine PiLp.ext fun a => ?_
  have m := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) a).map_tsum (sFj se se k)
  simp only [PiLp.proj_apply] at m
  rw [PiLp.smul_apply, m, vE_apply, smul_eq_mul]
  unfold nonlin
  congr 1
  refine tsum_congr fun j => ?_
  unfold Fj
  rw [PiLp.smul_apply, vE_apply, smul_eq_mul, inner_kv]
  congr 1
  have e : ∑ i, u j i * (((k - j) i : ℤ) : ℂ)
      = ∑ i, ((k i : ℤ) : ℂ) * u j i - ∑ i, ((j i : ℤ) : ℂ) * u j i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.sub_apply]; push_cast; ring
  rw [e, hd j, sub_zero]

def cross (R v : Field) : Field := lerayField (nonlin (R + v)) - lerayField (nonlin R) - lerayField (nonlin v)

lemma cross_le {R v : Field} (dR : DivFree R) (dv : DivFree v) (sR : Summable (em R)) (sv : Summable (em v))
    (k : Mode) : em (cross R v) k / rho k ≤ ∑' j, Tm R v j (k - j) := by
  by_cases hk : k = 0
  · have : rho k = 0 := by rw [hk, Jacobs.Geometry.HighSelf.rho_eq]; simp [modeSq]
    rw [this, div_zero]; exact tsum_nonneg fun _ => Tm_nn _ _ _ _
  have nk : 0 < ‖kv k‖ := by
    rw [norm_pos_iff]; intro h; apply hk
    funext i
    have := congrArg (fun z : C3 => z i) h
    simpa using this
  have dsum' : DivFree (R + v) := fun q => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; rw [dR q, dv q, add_zero]
  have ssum : Summable (em (R + v)) := se_add sR sv
  have sRv := sFj sR sv k
  have svR := sFj sv sR k
  have sRR := sFj sR sR k
  have svv := sFj sv sv k
  have split : ∀ j, Fj (R + v) (R + v) k j = Fj R R k j + Fj R v k j + Fj v R k j + Fj v v k j := by
    intro j
    unfold Fj
    rw [show vE ((R + v) j) = vE (R j) + vE (v j) from rfl,
      show vE ((R + v) (k - j)) = vE (R (k - j)) + vE (v (k - j)) from rfl,
      inner_add_right, add_smul, smul_add, smul_add]
    abel
  have tsplit : ∑' j, Fj (R + v) (R + v) k j
      = ∑' j, Fj R R k j + ∑' j, Fj R v k j + ∑' j, Fj v R k j + ∑' j, Fj v v k j := by
    rw [tsum_congr split, ((sRR.add sRv).add svR).tsum_add svv, (sRR.add sRv).tsum_add svR, sRR.tsum_add sRv]
  obtain ⟨P, hP⟩ : ∃ P : Mode → C3, P = fun j => Fj R v k j + Fj v R k (k - j) := ⟨_, rfl⟩
  have svR' : Summable fun j => Fj v R k (k - j) := (Equiv.subLeft k).summable_iff.2 svR
  have tvR : ∑' j, Fj v R k (k - j) = ∑' j, Fj v R k j := (Equiv.subLeft k).tsum_eq (Fj v R k)
  have sP : Summable P := by rw [hP]; exact sRv.add svR'
  have tP : ∑' j, P j = ∑' j, Fj R v k j + ∑' j, Fj v R k j := by rw [hP, sRv.tsum_add svR', tvR]
  have C : vE (cross R v k) = pr (kv k) ((2 * π * Complex.I) • ∑' j, P j) := by
    have e : ∀ f : Field, vE (lerayField (nonlin f) k) = pr (kv k) (vE (nonlin f k)) := fun f => (pr_kv hk _).symm
    have c1 : vE (cross R v k) = vE (lerayField (nonlin (R + v)) k) - vE (lerayField (nonlin R) k)
        - vE (lerayField (nonlin v) k) := rfl
    rw [c1, e, e, e, conv dsum' ssum, conv dR sR, conv dv sv, tsplit, tP]
    simp only [← Jacobs.Geometry.Pair.prL_apply]
    rw [← map_sub, ← map_sub]
    congr 1
    simp only [smul_add]; abel
  have sPn : Summable fun j => ‖pr (kv k) (P j)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => Jacobs.Geometry.Pair.pr_le _ _) sP.norm
  have b : ‖vE (cross R v k)‖ ≤ (2 * π) * ∑' j, ‖pr (kv k) (P j)‖ := by
    have n : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    rw [C, Jacobs.Geometry.Pair.pr_smul, norm_smul, n]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have m := (Jacobs.Geometry.Pair.prL (kv k)).map_tsum sP
    simp only [Jacobs.Geometry.Pair.prL_apply] at m
    rw [m]; exact norm_tsum_le_tsum_norm sPn
  have t : (fun j => Tm R v j (k - j)) = fun j => ‖pr (kv k) (P j)‖ / ‖kv k‖ := by
    funext j
    unfold Tm Jacobs.Geometry.Pair.Tp
    rw [← kv_add, add_sub_cancel, hP]
    simp only [Fj, sub_sub_cancel]
    rfl
  rw [← norm_vE, t, tsum_div_const, rho_kv, div_le_iff₀ (by positivity)]
  refine b.trans (le_of_eq ?_)
  field_simp

lemma pairsum2 {f g : Field} (sf : Summable (em f)) (sg : Summable (em g)) (F : Finset Mode) :
    ∑ k ∈ F, ∑' j, Tm f g j (k - j) ≤ NN f g := by
  let e : Mode × Mode ≃ Mode × Mode :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun z => (z.1 + z.2, z.1)
      left_inv := fun p => by simp
      right_inv := fun z => by simp }
  have s : Summable fun p : Mode × Mode => Tm f g p.2 (p.1 - p.2) := (e.summable_iff).2 (sNN sf sg)
  have t : ∑' p : Mode × Mode, Tm f g p.2 (p.1 - p.2) = NN f g := e.tsum_eq (fun z => Tm f g z.1 z.2)
  have inner : ∀ k, Summable fun j => Tm f g j (k - j) := fun k => s.prod_factor k
  have outer : Summable fun k => ∑' j, Tm f g j (k - j) := s.prod
  rw [← t, s.tsum_prod]
  exact outer.sum_le_tsum F fun k _ => tsum_nonneg fun _ => Tm_nn _ _ _ _

structure Ctl (T : ℝ) (a : Field) (R G : ℝ → Field) (φ s : ℝ → ℝ) : Prop where
  init : R 0 = a
  cls : ∀ x ∈ Icc (0:ℝ) T, DivFree (R x) ∧ IsRealField (R x) ∧ R x 0 = 0
  major : ∃ M : Mode → ℝ, Summable M ∧ ∀ x ∈ Icc (0:ℝ) T, ∀ k, be (R x) k ≤ M k
  cont : ∀ k i, ContinuousOn (fun x => R x k i) (Icc 0 T)
  deriv : ∀ x ∈ Ioo (0:ℝ) T, ∀ k i,
    HasDerivAt (fun y => R y k i) (-((waveSq k : ℝ) : ℂ) * R x k i - G x k i) x
  phic : ContinuousOn φ (Icc 0 T)
  sc : ContinuousOn s (Icc 0 T)
  phi0 : ∀ x ∈ Icc (0:ℝ) T, 0 ≤ φ x
  s0 : ∀ x ∈ Icc (0:ℝ) T, 0 ≤ s x
  src : ∀ x ∈ Icc (0:ℝ) T, ∀ F : Finset Mode, ∑ k ∈ F, em (lerayField (nonlin (R x)) - G x) k / rho k ≤ φ x
  wiener : ∀ x ∈ Icc (0:ℝ) T, ∑' k, em (R x) k ≤ 2 * s x
  crs : ∀ x ∈ Icc (0:ℝ) T, ∀ v : Field, DivFree v → Summable (em v) → NN (R x) v ≤ s x * ∑' k, em v k

def V (R u : ℝ → Field) (x : ℝ) : Field := u x - R x
def Yv (R u : ℝ → Field) (x : ℝ) : ℝ := ∑' k, em (V R u x) k / rho k
def Zv (R u : ℝ → Field) (x : ℝ) : ℝ := ∑' k, be (V R u x) k
def gg (φ s : ℝ → ℝ) (R u : ℝ → Field) (x : ℝ) : ℝ :=
  φ x + s x * Real.sqrt (Yv R u x * Zv R u x) + 385 / 1000 * (Yv R u x * Zv R u x)

lemma Y_nn (R u : ℝ → Field) (x : ℝ) : 0 ≤ Yv R u x :=
  tsum_nonneg fun k => div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k)

lemma Z_nn (R u : ℝ → Field) (x : ℝ) : 0 ≤ Zv R u x := tsum_nonneg fun k => Jacobs.Geometry.HighSelf.be_nn _ _

section history

variable {T : ℝ} {a h : Field} {R G u : ℝ → Field} {φ s : ℝ → ℝ} (C : Ctl T a R G φ s) (Da : Data a)
  (H : Data h) (hT : 0 ≤ T) (hu : MildSolution 2 1 T (a + h) u)
include C Da H hT hu

lemma se_R {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) : Summable (em (R x)) := by
  obtain ⟨M, sM, hM⟩ := C.major
  exact Summable.of_nonneg_of_le (fun k => Jacobs.Geometry.HighSelf.em_nn _ _)
    (fun k => (em_le_be (C.cls x hx).2.2 k).trans (hM x hx k)) sM

lemma v_facts {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) : DivFree (V R u x) ∧ IsRealField (V R u x) ∧ V R u x 0 = 0 := by
  have c := cls_along one_pos hu (data_sum Da H) hx
  obtain ⟨d, r, m⟩ := C.cls x hx
  refine ⟨fun k => ?_, fun k i => ?_, ?_⟩
  · have a1 := c.div k
    have b1 := d k
    simp only [V, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [a1, b1, sub_zero]
  · simp only [V, Pi.sub_apply, star_sub]
    rw [c.real k i, r k i]
  · unfold V; rw [Pi.sub_apply, c.mean, m, sub_zero]

lemma v_major : ∃ M : Mode → ℝ, Summable M ∧ (∀ k, 0 ≤ M k) ∧ ∀ x ∈ Icc (0:ℝ) T, ∀ k, be (V R u x) k ≤ M k := by
  obtain ⟨S, sS, S0, hS⟩ := major hu (data_sum Da H)
  obtain ⟨M, sM, hM⟩ := C.major
  have M0 : ∀ k, 0 ≤ M k := fun k =>
    (Jacobs.Geometry.HighSelf.be_nn (R 0) k).trans (hM 0 ⟨le_rfl, hT⟩ k)
  refine ⟨fun k => S k + M k, sS.add sM, fun k => add_nonneg (S0 k) (M0 k), fun x hx k => ?_⟩
  have h1 : em (V R u x) k ≤ em (u x) k + em (R x) k := by
    rw [← norm_vE, ← norm_vE, ← norm_vE]
    have e : vE (V R u x k) = vE (u x k) - vE (R x k) := rfl
    rw [e]; exact norm_sub_le _ _
  have h3 := hS x hx k
  have h4 := hM x hx k
  have r := Jacobs.Geometry.HighSelf.rho_nn k
  unfold Jacobs.Geometry.HighSelf.be at h3 h4 ⊢
  have := mul_le_mul_of_nonneg_left h1 r
  linarith

lemma v_sum {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) :
    Summable (be (V R u x)) ∧ Summable (em (V R u x)) ∧ Summable fun k => em (V R u x) k / rho k := by
  obtain ⟨M, sM, _, hM⟩ := v_major C Da H hT hu
  have m := (v_facts C Da H hT hu hx).2.2
  have s1 : Summable (be (V R u x)) :=
    Summable.of_nonneg_of_le (fun k => Jacobs.Geometry.HighSelf.be_nn _ _) (hM x hx) sM
  have s2 : Summable (em (V R u x)) :=
    Summable.of_nonneg_of_le (fun k => Jacobs.Geometry.HighSelf.em_nn _ _) (fun k => em_le_be m k) s1
  refine ⟨s1, s2, Summable.of_nonneg_of_le (fun k => ?_) (fun k => y_le m k) s2⟩
  exact div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k)

lemma v_mode_cont (k : Mode) : ContinuousOn (fun x => modeE (V R u x) k) (Icc 0 T) := by
  unfold modeE
  refine continuousOn_finsetSum _ fun i _ => ?_
  exact ((mode_cont hT hu k i).sub (C.cont k i)).norm.pow 2

lemma v_em_cont (k : Mode) : ContinuousOn (fun x => em (V R u x) k) (Icc 0 T) := (v_mode_cont C Da H hT hu k).sqrt

lemma Y_cont : ContinuousOn (Yv R u) (Icc 0 T) := by
  obtain ⟨M, sM, _, hM⟩ := v_major C Da H hT hu
  refine continuousOn_tsum (fun k => (v_em_cont C Da H hT hu k).div_const _) sM fun k x hx => ?_
  have m := (v_facts C Da H hT hu hx).2.2
  rw [Real.norm_of_nonneg (div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k))]
  exact (y_le m k).trans ((em_le_be m k).trans (hM x hx k))

lemma Z_cont : ContinuousOn (Zv R u) (Icc 0 T) := by
  obtain ⟨M, sM, _, hM⟩ := v_major C Da H hT hu
  refine continuousOn_tsum (fun k => continuousOn_const.mul (v_em_cont C Da H hT hu k)) sM fun k x hx => ?_
  rw [Real.norm_of_nonneg (Jacobs.Geometry.HighSelf.be_nn _ _)]
  exact hM x hx k

lemma g_cont : ContinuousOn (gg φ s R u) (Icc 0 T) := by
  have y := Y_cont C Da H hT hu
  have z := Z_cont C Da H hT hu
  unfold gg
  exact (C.phic.add (C.sc.mul (y.mul z).sqrt)).add (continuousOn_const.mul (y.mul z))

lemma source_total {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) (F : Finset Mode) :
    ∑ k ∈ F, em (lerayField (nonlin (u x)) - G x) k / rho k ≤ gg φ s R u x := by
  obtain ⟨sb, se, sy⟩ := v_sum C Da H hT hu hx
  obtain ⟨vd, vr, vm⟩ := v_facts C Da H hT hu hx
  have sR := se_R C Da H hT hu hx
  have eu : u x = R x + V R u x := by unfold V; rw [add_sub_cancel]
  have split : lerayField (nonlin (u x)) - G x = (lerayField (nonlin (R x)) - G x) + cross (R x) (V R u x)
      + lerayField (nonlin (V R u x)) := by
    unfold cross; rw [← eu]; abel
  have tri : ∀ k, em (lerayField (nonlin (u x)) - G x) k ≤ em (lerayField (nonlin (R x)) - G x) k
      + em (cross (R x) (V R u x)) k + em (lerayField (nonlin (V R u x))) k := by
    intro k
    have e : vE ((lerayField (nonlin (u x)) - G x) k) = vE ((lerayField (nonlin (R x)) - G x) k)
        + vE (cross (R x) (V R u x) k) + vE (lerayField (nonlin (V R u x)) k) := by
      rw [split]; rfl
    rw [← norm_vE, ← norm_vE (lerayField (nonlin (R x)) - G x), ← norm_vE (cross (R x) (V R u x)),
      ← norm_vE (lerayField (nonlin (V R u x))), e]
    exact norm_add₃_le
  have each : ∀ k ∈ F, em (lerayField (nonlin (u x)) - G x) k / rho k
      ≤ em (lerayField (nonlin (R x)) - G x) k / rho k + ∑' j, Tm (R x) (V R u x) j (k - j)
        + (1 / 2) * ∑' j, Tm (V R u x) (V R u x) j (k - j) := by
    intro k _
    have r := Jacobs.Geometry.HighSelf.rho_nn k
    refine (div_le_div_of_nonneg_right (tri k) r).trans ?_
    rw [add_div, add_div]
    exact add_le_add (add_le_add le_rfl (cross_le (C.cls x hx).1 vd sR se k)) (source_le vd se k)
  have h1 := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have p := C.src x hx F
  have q := (pairsum2 sR se F).trans (C.crs x hx _ vd se)
  have w := (pairsum se F).trans (NN_vv vd vr vm se sb sy)
  have V1 := V_le vm sy sb
  change _ ≤ Real.sqrt (Yv R u x * Zv R u x) at V1
  change _ ≤ 4 / (3 * Real.sqrt 3) * Yv R u x * Zv R u x at w
  have s1 := mul_le_mul_of_nonneg_left V1 (C.s0 x hx)
  have k1 := mul_le_mul_of_nonneg_right kappa_le (mul_nonneg (Y_nn R u x) (Z_nn R u x))
  have id : (1 / 2 : ℝ) * (4 / (3 * Real.sqrt 3) * Yv R u x * Zv R u x)
      = 2 / (3 * Real.sqrt 3) * (Yv R u x * Zv R u x) := by ring
  have w2 := mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 1 / 2)
  rw [id] at w2
  unfold gg
  linarith

lemma key {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : Yv R u t ≤ Yh h + ∫ x in (0:ℝ)..t, (gg φ s R u x - Zv R u x) := by
  have t0 : 0 ≤ t := ht.1
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl ht.2
  obtain ⟨M, sM, M0, hM⟩ := v_major C Da H hT hu
  have ig : IntervalIntegrable (gg φ s R u) volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le t0]; exact (g_cont C Da H hT hu).mono sub
  have iz : IntervalIntegrable (Zv R u) volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le t0]; exact (Z_cont C Da H hT hu).mono sub
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨η, hη⟩ : ∃ η, η = δ / (2 + t) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have ηe : η * (2 + t) = δ := by rw [hη]; exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨F, hF⟩ : ∃ F : Finset Mode, ∑' k, M k - η < ∑ k ∈ F, M k :=
    ((tendsto_order.1 sM.hasSum).1 _ (by linarith)).exists
  obtain ⟨K, hK⟩ : ∃ K : Finset Mode, K = F.erase 0 := ⟨_, rfl⟩
  have rpos : ∀ k ∈ K, 0 < rho k := fun k hk => by
    rw [hK] at hk; exact lt_of_lt_of_le one_pos (rho_ge (Finset.mem_erase.1 hk).1)
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ k ∈ K, rho k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ k ∈ K, (rho k)⁻¹ := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; exact Finset.sum_nonneg fun k _ => Jacobs.Geometry.HighSelf.rho_nn k
  have Q0 : 0 ≤ Q := by
    rw [hQ]; exact Finset.sum_nonneg fun k _ => inv_nonneg.2 (Jacobs.Geometry.HighSelf.rho_nn k)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = η / (P * t + Q + 1) := ⟨_, rfl⟩
  have D0 : 0 < P * t + Q + 1 := by positivity
  have ε0 : 0 < ε := by rw [hε]; positivity
  have εe : ε * (P * t + Q) ≤ η := by
    have : ε * (P * t + Q + 1) = η := by rw [hε]; exact div_mul_cancel₀ _ D0.ne'
    nlinarith
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun x => ∑ k ∈ K, Real.sqrt (ε ^ 2 + modeE (V R u x) k) / rho k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun x => ∑ k ∈ K, rho k * em (V R u x) k := ⟨_, rfl⟩
  have bc : ContinuousOn b (Icc 0 t) := by
    rw [hb]; exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((v_em_cont C Da H hT hu k).mono sub)
  have ib : IntervalIntegrable b volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le t0]; exact bc
  have Φc : ContinuousOn Φ (Icc 0 t) := by
    rw [hΦ]
    exact continuousOn_finsetSum _ fun k _ =>
      ((continuousOn_const.add ((v_mode_cont C Da H hT hu k).mono sub)).sqrt).div_const _
  obtain ⟨W, hW⟩ : ∃ W : ℝ → Field, W = fun x => lerayField (nonlin (u x)) - G x := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ → Mode → ℝ, X = fun x k => ∑ i, (W x k i * star (V R u x k i)).re := ⟨_, rfl⟩
  have dm : ∀ x ∈ Ioo (0:ℝ) T, ∀ k, HasDerivAt (fun y => modeE (V R u y) k)
      (-(2 * 1) * (waveSq k * modeE (V R u x) k) - 2 * X x k) x := by
    intro x xo k
    have dv : ∀ i, HasDerivAt (fun y => V R u y k i) (-((waveSq k : ℝ) : ℂ) * V R u x k i - W x k i) x := by
      intro i
      have d1 := mode_deriv hu k i xo
      have d2 := C.deriv x xo k i
      refine (d1.sub d2).congr_deriv ?_
      simp only [hW, V, Pi.sub_apply, one_mul]
      ring
    have h' : HasDerivAt (fun y => ∑ i, ‖V R u y k i‖ ^ 2) _ x := HasDerivAt.fun_sum fun i _ => (dv i).norm_sq
    refine h'.congr_deriv ?_
    rw [hX]
    unfold modeE
    have each : ∀ i, 2 * inner ℝ (V R u x k i) (-((waveSq k : ℝ) : ℂ) * V R u x k i - W x k i)
        = -(2 * 1) * (waveSq k * ‖V R u x k i‖ ^ 2) - 2 * (W x k i * star (V R u x k i)).re := by
      intro i
      rw [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.star_def]
      ring
    simp only [each]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
    · rw [Finset.mul_sum]
  have xb : ∀ x k, |X x k| ≤ Real.sqrt (modeE (V R u x) k) * Real.sqrt (modeE (W x) k) := by
    intro x k
    rw [hX]
    unfold modeE
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        |(W x k i * star (V R u x k i)).re| ≤ ‖V R u x k i‖ * ‖W x k i‖ := fun i _ => by
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_star, mul_comm]
    exact (Finset.sum_le_sum h1).trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  have main := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le t0 Φc
    (g' := fun x => ∑ k ∈ K, (-(2 * 1) * (waveSq k * modeE (V R u x) k) - 2 * X x k)
      / (2 * Real.sqrt (ε ^ 2 + modeE (V R u x) k)) / rho k)
    (φ := fun x => gg φ s R u x - b x + ε * P)
    (fun x hx => by
      have xo : x ∈ Ioo (0:ℝ) T := ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩
      rw [hΦ]
      refine (HasDerivAt.fun_sum fun k _ => ?_).hasDerivWithinAt
      have d := (dm x xo k).const_add (ε ^ 2)
      have p : ε ^ 2 + modeE (V R u x) k ≠ 0 :=
        (add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun a _ => sq_nonneg _)).ne'
      exact (d.sqrt p).div_const _)
    ((((g_cont C Da H hT hu).mono sub).sub bc).add continuousOn_const).integrableOn_Icc
    (fun x hx => by
      have xc : x ∈ Icc (0:ℝ) T := sub (Ioo_subset_Icc_self hx)
      have each : ∀ k ∈ K, (-(2 * 1) * (waveSq k * modeE (V R u x) k) - 2 * X x k)
          / (2 * Real.sqrt (ε ^ 2 + modeE (V R u x) k)) / rho k
          ≤ Real.sqrt (modeE (W x) k) / rho k - rho k * em (V R u x) k + ε * rho k := by
        intro k hk
        have r := rpos k hk
        rw [← Jacobs.Geometry.HighSelf.rho_sq]
        refine one_mode r ε0 (Finset.sum_nonneg fun a _ => sq_nonneg _)
          (div_nonneg (Real.sqrt_nonneg _) r.le) ((xb x k).trans_eq ?_)
        field_simp
      refine (Finset.sum_le_sum each).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hP]
      have st := source_total C Da H hT hu xc K
      have st' : ∑ k ∈ K, Real.sqrt (modeE (W x) k) / rho k ≤ gg φ s R u x := by rw [hW]; exact st
      have e : b x = ∑ k ∈ K, rho k * em (V R u x) k := by rw [hb]
      rw [e]; linarith)
  have eI : ∫ x in (0:ℝ)..t, (gg φ s R u x - b x + ε * P)
      = (∫ x in (0:ℝ)..t, gg φ s R u x) - (∫ x in (0:ℝ)..t, b x) + ε * P * t := by
    rw [intervalIntegral.integral_add (ig.sub ib) intervalIntegrable_const, intervalIntegral.integral_sub ig ib,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  rw [eI] at main
  have erase : ∀ f : Mode → ℝ, f 0 = 0 → ∑ k ∈ F, f k = ∑ k ∈ K, f k := fun f h0 => by
    rw [hK, Finset.sum_erase F h0]
  have A1 : ∫ x in (0:ℝ)..t, Zv R u x ≤ (∫ x in (0:ℝ)..t, b x) + η * t := by
    have mono := intervalIntegral.integral_mono_on t0 iz (ib.add intervalIntegrable_const) (g := fun x => b x + η)
      fun x hx => by
        have xc := sub hx
        have h' := head_le sM (v_sum C Da H hT hu xc).1 (hM x xc) F
        have e : ∑ k ∈ F, be (V R u x) k = b x := by
          rw [erase _ (by
            show rho 0 * em (V R u x) 0 = 0
            rw [em0 (v_facts C Da H hT hu xc).2.2, mul_zero]), hb]
          rfl
        rw [e] at h'
        show Zv R u x ≤ b x + η
        unfold Zv; linarith
    rw [intervalIntegral.integral_add ib intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at mono
    linarith
  have A2 : Yv R u t ≤ Φ t + η := by
    have m := (v_facts C Da H hT hu ht).2.2
    have h' := head_le sM (v_sum C Da H hT hu ht).2.2
      (fun k => (y_le m k).trans ((em_le_be m k).trans (hM t ht k))) F
    have l : ∑ k ∈ F, em (V R u t) k / rho k ≤ Φ t := by
      rw [erase _ (by show em (V R u t) 0 / rho 0 = 0; rw [em0 m, zero_div]), hΦ]
      refine Finset.sum_le_sum fun k hk => ?_
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])) (rpos k hk).le
    unfold Yv; linarith
  have A3 : Φ 0 ≤ ε * Q + Yh h := by
    have v0 : V R u 0 = h := by
      unfold V
      rw [hu.initial, C.init, add_sub_cancel_left]
    have sy : Summable fun k => em h k / rho k := by
      have := (v_sum C Da H hT hu (⟨le_rfl, hT⟩ : (0:ℝ) ∈ Icc (0:ℝ) T)).2.2
      rwa [v0] at this
    have one : ∀ k ∈ K, Real.sqrt (ε ^ 2 + modeE (V R u 0) k) / rho k ≤ ε * (rho k)⁻¹ + em h k / rho k := by
      intro k hk
      rw [v0]
      have r := rpos k hk
      have m0 : 0 ≤ modeE h k := Finset.sum_nonneg fun a _ => sq_nonneg _
      have s' : Real.sqrt (ε ^ 2 + modeE h k) ≤ ε + em h k := by
        have e0 := Jacobs.Geometry.HighSelf.em_nn h k
        have q : em h k ^ 2 = modeE h k := Real.sq_sqrt m0
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith [mul_nonneg ε0.le e0]
      rw [← div_eq_mul_inv, ← add_div]
      exact div_le_div_of_nonneg_right s' r.le
    rw [hΦ]
    refine (Finset.sum_le_sum one).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hQ]
    exact add_le_add le_rfl (sy.sum_le_tsum K fun k _ =>
      div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k))
  rw [intervalIntegral.integral_sub ig iz]
  have b2 := εe
  nlinarith

lemma major_facts :
    ContinuousOn (fun t => Yh h + ∫ x in (0:ℝ)..t, (gg φ s R u x - Zv R u x)) (Icc 0 T)
    ∧ (∀ x ∈ Ioo (0:ℝ) T, HasDerivAt (fun t => Yh h + ∫ x in (0:ℝ)..t, (gg φ s R u x - Zv R u x))
        (gg φ s R u x - Zv R u x) x)
    ∧ (∀ x ∈ Icc (0:ℝ) T, ∀ P : ℝ, Yv R u x ≤ P → 385 / 1000 * P < 1 →
        gg φ s R u x - Zv R u x ≤ φ x + s x ^ 2 * P / (4 * (1 - 385 / 1000 * P))) := by
  have hc : ContinuousOn (fun x => gg φ s R u x - Zv R u x) (Icc 0 T) :=
    (g_cont C Da H hT hu).sub (Z_cont C Da H hT hu)
  refine ⟨?_, ?_, ?_⟩
  · have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := fun x => gg φ s R u x - Zv R u x) (by rw [uIcc_of_le hT]; exact hc.integrableOn_Icc)
    rw [uIcc_of_le hT] at this
    exact continuousOn_const.add this
  · intro x hx
    have hco : ContinuousOn (fun x => gg φ s R u x - Zv R u x) (Ioo 0 T) := hc.mono Ioo_subset_Icc_self
    have hi : IntervalIntegrable (fun x => gg φ s R u x - Zv R u x) volume 0 x := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hx.1.le]; exact hc.mono (Icc_subset_Icc_right hx.2.le)
    exact (intervalIntegral.integral_hasDerivAt_right hi
      (hco.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hco.continuousAt (isOpen_Ioo.mem_nhds hx))).const_add _
  · intro x hx P hP cP
    have y0 := Y_nn R u x
    have z0 := Z_nn R u x
    have P0 : 0 ≤ P := y0.trans hP
    have cq : 0 < 1 - 385 / 1000 * P := by linarith
    have yz := mul_le_mul_of_nonneg_right hP z0
    have s1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt yz) (C.s0 x hx)
    have g2 := am (a := s x) cq P0 z0
    have zz : (1 - 385 / 1000 * P) * Zv R u x = Zv R u x - 385 / 1000 * (P * Zv R u x) := by ring
    have k := mul_le_mul_of_nonneg_left yz (by norm_num : (0:ℝ) ≤ 385 / 1000)
    unfold gg
    linarith

lemma first_hit {P : ℝ → ℝ} {L t : ℝ} (Pc : ContinuousOn P (Icc 0 T)) (start : P 0 < L) (ht : t ∈ Icc (0:ℝ) T)
    (big : L ≤ P t) : ∃ t1 ∈ Icc (0:ℝ) T, P t1 = L ∧ ∀ x ∈ Icc (0:ℝ) t1, P x ≤ L := by
  have cl : IsClosed {x | x ∈ Icc (0:ℝ) T ∧ L ≤ P x} := isClosed_Icc.isClosed_le continuousOn_const Pc
  have cp : IsCompact {x | x ∈ Icc (0:ℝ) T ∧ L ≤ P x} := isCompact_Icc.of_isClosed_subset cl fun x hx => hx.1
  obtain ⟨t1, ⟨t1I, t1Q⟩, least⟩ := cp.exists_isLeast ⟨t, ht, big⟩
  have sub : Icc (0:ℝ) t1 ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl t1I.2
  have le : ∀ x ∈ Icc (0:ℝ) t1, P x ≤ L := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with e | e
    · obtain ⟨y, yI, ey⟩ := intermediate_value_Icc t1I.1 (Pc.mono sub)
        (show L ∈ Icc (P 0) (P t1) from ⟨start.le, t1Q⟩)
      have := least (show y ∈ {x | x ∈ Icc (0:ℝ) T ∧ L ≤ P x} from ⟨sub yI, ey.symm.le⟩)
      have y1 : y = t1 := le_antisymm yI.2 this
      rw [e, ← y1]; exact ey.le
    · by_contra c
      have := least (show x ∈ {x | x ∈ Icc (0:ℝ) T ∧ L ≤ P x} from ⟨sub hx, (not_le.1 c).le⟩)
      linarith
  exact ⟨t1, t1I, le_antisymm (le t1 ⟨t1I.1, le_rfl⟩) t1Q, le⟩

lemma barrier_weight {y0 K0 K1 Rb : ℝ} {w : ℝ → ℝ} (K00 : 0 < K0) (m0 : 0 < mK K0 K1) (y00 : 0 ≤ y0)
    (y0R : y0 < Rb) (cR : 385 / 1000 * Rb < 1) (gap : LL K0 K1 y0 + 1 ≤ LL K0 K1 Rb)
    (wc : ContinuousOn w (Icc 0 T)) (w0 : ∀ x ∈ Icc (0:ℝ) T, 0 ≤ w x) (wI : ∫ x in (0:ℝ)..T, w x < 1)
    (hp : ∀ x ∈ Icc (0:ℝ) T, φ x ≤ K0 * w x) (hs : ∀ x ∈ Icc (0:ℝ) T, s x ^ 2 ≤ 4 * K1 * w x)
    (hy : Yh h ≤ y0) : ∀ t ∈ Icc (0:ℝ) T, Yh h + ∫ x in (0:ℝ)..t, (gg φ s R u x - Zv R u x) < Rb := by
  obtain ⟨Qf, hQf⟩ : ∃ Qf : ℝ → ℝ, Qf = fun t => Yh h + ∫ x in (0:ℝ)..t, (gg φ s R u x - Zv R u x) := ⟨_, rfl⟩
  obtain ⟨Qc, Qd, Qg⟩ := major_facts C Da H hT hu
  rw [← hQf] at Qc
  replace Qd : ∀ x ∈ Ioo (0:ℝ) T, HasDerivAt Qf (gg φ s R u x - Zv R u x) x := by rw [hQf]; exact Qd
  intro t ht
  by_contra big
  replace big : Rb ≤ Qf t := by rw [hQf]; exact not_lt.1 big
  have Q0 : Qf 0 = Yh h := by rw [hQf]; simp only [intervalIntegral.integral_same, add_zero]
  obtain ⟨t1, t1I, Qt1, le⟩ := first_hit C Da H hT hu Qc (by rw [Q0]; exact lt_of_le_of_lt hy y0R) ht big
  have sub : Icc (0:ℝ) t1 ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl t1I.2
  have YQ : ∀ x ∈ Icc (0:ℝ) T, Yv R u x ≤ Qf x := fun x hx => by rw [hQf]; exact key C Da H hT hu hx
  have nn : ∀ x ∈ Icc (0:ℝ) t1, 0 ≤ Qf x := fun x hx => (Y_nn R u x).trans (YQ x (sub hx))
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, c = 385 / 1000 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = mK K0 K1 := ⟨_, rfl⟩
  have me : m = K1 - c * K0 := by rw [hm, hc']; rfl
  have c0 : 0 < c := by rw [hc']; norm_num
  have mp : 0 < m := by rw [hm]; exact m0
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℝ, L = fun y => -(c * y) / m + (1 + c * K0 / m) / m * Real.log (1 + m * y / K0) := ⟨_, rfl⟩
  have eL : ∀ y, L y = LL K0 K1 y := fun y => by rw [hL, hm, hc']; rfl
  obtain ⟨Wf, hWf⟩ : ∃ Wf : ℝ → ℝ, Wf = fun t => ∫ x in (0:ℝ)..t, w x := ⟨_, rfl⟩
  have Wc : ContinuousOn Wf (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := w) (by rw [uIcc_of_le hT]; exact wc.integrableOn_Icc)
    rw [uIcc_of_le hT] at this
    rw [hWf]; exact this
  have Wd : ∀ x ∈ Ioo (0:ℝ) T, HasDerivAt Wf (w x) x := by
    intro x hx
    have hco : ContinuousOn w (Ioo 0 T) := wc.mono Ioo_subset_Icc_self
    have hi : IntervalIntegrable w volume 0 x := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hx.1.le]; exact wc.mono (Icc_subset_Icc_right hx.2.le)
    rw [hWf]
    exact intervalIntegral.integral_hasDerivAt_right hi
      (hco.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hco.continuousAt (isOpen_Ioo.mem_nhds hx))
  obtain ⟨Ff, hFf⟩ : ∃ Ff : ℝ → ℝ, Ff = fun x => L (Qf x) - Wf x := ⟨_, rfl⟩
  have argpos : ∀ x ∈ Icc (0:ℝ) t1, 0 < 1 + m * Qf x / K0 := fun x hx => by
    have := nn x hx; positivity
  have Fc : ContinuousOn Ff (Icc 0 t1) := by
    have q := Qc.mono sub
    have l : ContinuousOn (fun x => Real.log (1 + m * Qf x / K0)) (Icc 0 t1) :=
      ContinuousOn.log (continuousOn_const.add ((continuousOn_const.mul q).div_const _))
        fun x hx => (argpos x hx).ne'
    rw [hFf, hL]
    exact ((((continuousOn_const.mul q).neg.div_const _).add (continuousOn_const.mul l))).sub (Wc.mono sub)
  have anti : AntitoneOn Ff (Icc 0 t1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) Fc
      (f' := fun x => (1 - c * Qf x) / (K0 + m * Qf x) * (gg φ s R u x - Zv R u x) - w x)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢
      have xT : x ∈ Ioo (0:ℝ) T := ⟨hx.1, lt_of_lt_of_le hx.2 t1I.2⟩
      have xI : x ∈ Icc (0:ℝ) t1 := Ioo_subset_Icc_self hx
      have dQ := Qd x xT
      have darg : HasDerivAt (fun x => 1 + m * Qf x / K0) (m * (gg φ s R u x - Zv R u x) / K0) x :=
        ((dQ.const_mul m).div_const K0).const_add 1
      have dl := darg.log (argpos x xI).ne'
      have dlin : HasDerivAt (fun x => -(c * Qf x) / m) (-(c * (gg φ s R u x - Zv R u x)) / m) x :=
        (dQ.const_mul c).neg.div_const m
      have d := (dlin.add (dl.const_mul ((1 + c * K0 / m) / m))).sub (Wd x xT)
      have eF : Ff = fun x => -(c * Qf x) / m + (1 + c * K0 / m) / m * Real.log (1 + m * Qf x / K0) - Wf x := by
        rw [hFf, hL]
      rw [eF]
      refine (d.congr_deriv ?_).hasDerivWithinAt
      have q0 := nn x xI
      have p1 : K0 + m * Qf x ≠ 0 := by positivity
      have p2 : 1 + m * Qf x / K0 ≠ 0 := (argpos x xI).ne'
      have p3 : m ≠ 0 := mp.ne'
      have p4 : K0 ≠ 0 := K00.ne'
      field_simp
      ring
    · rw [interior_Icc] at hx
      have xI : x ∈ Icc (0:ℝ) t1 := Ioo_subset_Icc_self hx
      have xT : x ∈ Icc (0:ℝ) T := sub xI
      have q0 := nn x xI
      have q1 := le x xI
      have cP : 385 / 1000 * Qf x < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left q1 (by norm_num)) cR
      have cq : 0 < 1 - c * Qf x := by rw [hc']; linarith
      have g1 := Qg x xT (Qf x) (YQ x xT) cP
      rw [← hc'] at g1
      have w00 := w0 x xT
      have s1 : s x ^ 2 * Qf x / (4 * (1 - c * Qf x)) ≤ K1 * w x * Qf x / (1 - c * Qf x) := by
        have h2 := mul_le_mul_of_nonneg_right (hs x xT) (div_nonneg q0 cq.le)
        have l : s x ^ 2 * Qf x / (4 * (1 - c * Qf x)) = s x ^ 2 * (Qf x / (1 - c * Qf x)) / 4 := by
          field_simp
        have r : K1 * w x * Qf x / (1 - c * Qf x) = 4 * K1 * w x * (Qf x / (1 - c * Qf x)) / 4 := by
          field_simp
        rw [l, r]; linarith
      have gz : gg φ s R u x - Zv R u x ≤ w x * ((K0 + m * Qf x) / (1 - c * Qf x)) := by
        have r : w x * ((K0 + m * Qf x) / (1 - c * Qf x)) = K0 * w x + K1 * w x * Qf x / (1 - c * Qf x) := by
          have e : K0 + m * Qf x = K0 * (1 - c * Qf x) + K1 * Qf x := by rw [me]; ring
          rw [e]; field_simp
        rw [r]
        have := hp x xT
        linarith
      have d0 : 0 ≤ (1 - c * Qf x) / (K0 + m * Qf x) := div_nonneg cq.le (by positivity)
      have h2 := mul_le_mul_of_nonneg_left gz d0
      have id : (1 - c * Qf x) / (K0 + m * Qf x) * (w x * ((K0 + m * Qf x) / (1 - c * Qf x))) = w x := by
        have p1 : K0 + m * Qf x ≠ 0 := by positivity
        have p2 : 1 - c * Qf x ≠ 0 := cq.ne'
        field_simp
      rw [id] at h2
      linarith
  have F0 : Ff 0 = L (Yh h) := by
    rw [hFf, hWf]
    simp only [Q0, intervalIntegral.integral_same, sub_zero]
  have F1 := anti ⟨le_rfl, t1I.1⟩ ⟨t1I.1, le_rfl⟩ t1I.1
  rw [F0] at F1
  have e : Ff t1 = L Rb - Wf t1 := by rw [hFf]; simp only [Qt1]
  rw [e, eL, eL] at F1
  have W1 : Wf t1 < 1 := by
    refine lt_of_le_of_lt ?_ wI
    rw [hWf]
    refine intervalIntegral.integral_mono_interval le_rfl t1I.1 t1I.2 ?_ ?_
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => w0 x (Ioc_subset_Icc_self hx))
    · apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact wc
  have ymax : y0 ≤ 1000 / 385 := by linarith
  have mono := LL_mono K00 m0 ⟨Yh_nn h, hy.trans ymax⟩ ⟨y00, ymax⟩ hy
  linarith

lemma barrier_gron {y0 q Ip Is : ℝ} (cq : 385 / 1000 * q < 1) (hIp : ∫ x in (0:ℝ)..T, φ x ≤ Ip)
    (hIs : ∫ x in (0:ℝ)..T, s x ^ 2 ≤ Is) (small : (y0 + Ip) * Real.exp (Is / (4 * (1 - 385 / 1000 * q))) < q)
    (hy : Yh h ≤ y0) : ∀ t ∈ Icc (0:ℝ) T, Yh h + ∫ x in (0:ℝ)..t, (gg φ s R u x - Zv R u x) < q := by
  obtain ⟨Qf, hQf⟩ : ∃ Qf : ℝ → ℝ, Qf = fun t => Yh h + ∫ x in (0:ℝ)..t, (gg φ s R u x - Zv R u x) := ⟨_, rfl⟩
  obtain ⟨Qc, Qd, Qg⟩ := major_facts C Da H hT hu
  rw [← hQf] at Qc
  replace Qd : ∀ x ∈ Ioo (0:ℝ) T, HasDerivAt Qf (gg φ s R u x - Zv R u x) x := by rw [hQf]; exact Qd
  have ip : IntervalIntegrable φ volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact C.phic
  have i0 : 0 ≤ ∫ x in (0:ℝ)..T, φ x := intervalIntegral.integral_nonneg hT C.phi0
  have s20 : 0 ≤ ∫ x in (0:ℝ)..T, s x ^ 2 := intervalIntegral.integral_nonneg hT fun x _ => sq_nonneg _
  have d0 : 0 < 4 * (1 - 385 / 1000 * q) := by linarith
  have Ip0 : 0 ≤ Ip := i0.trans hIp
  have y00 : 0 ≤ y0 := (Yh_nn h).trans hy
  have E1 : 1 ≤ Real.exp (Is / (4 * (1 - 385 / 1000 * q))) :=
    Real.one_le_exp (div_nonneg (s20.trans hIs) d0.le)
  have y0q : y0 < q := by
    have := mul_le_mul_of_nonneg_left E1 (add_nonneg y00 Ip0)
    linarith
  intro t ht
  by_contra big
  replace big : q ≤ Qf t := by rw [hQf]; exact not_lt.1 big
  have Q0 : Qf 0 = Yh h := by rw [hQf]; simp only [intervalIntegral.integral_same, add_zero]
  obtain ⟨t1, t1I, Qt1, le⟩ := first_hit C Da H hT hu Qc (by rw [Q0]; exact lt_of_le_of_lt hy y0q) ht big
  have sub : Icc (0:ℝ) t1 ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl t1I.2
  have YQ : ∀ x ∈ Icc (0:ℝ) T, Yv R u x ≤ Qf x := fun x hx => by rw [hQf]; exact key C Da H hT hu hx
  have nn : ∀ x ∈ Icc (0:ℝ) t1, 0 ≤ Qf x := fun x hx => (Y_nn R u x).trans (YQ x (sub hx))
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 4 * (1 - 385 / 1000 * q) := ⟨_, rfl⟩
  have dp : 0 < d := by rw [hd]; exact d0
  have cc : ContinuousOn (fun x => s x ^ 2 / d) (Icc 0 T) := (C.sc.pow 2).div_const _
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ → ℝ, Cf = fun t => ∫ x in (0:ℝ)..t, s x ^ 2 / d := ⟨_, rfl⟩
  obtain ⟨Pf, hPf⟩ : ∃ Pf : ℝ → ℝ, Pf = fun t => ∫ x in (0:ℝ)..t, φ x := ⟨_, rfl⟩
  have prim : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 T) →
      ContinuousOn (fun t => ∫ x in (0:ℝ)..t, f x) (Icc 0 T)
      ∧ ∀ x ∈ Ioo (0:ℝ) T, HasDerivAt (fun t => ∫ x in (0:ℝ)..t, f x) (f x) x := by
    intro f fc
    constructor
    · have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
        (f := f) (by rw [uIcc_of_le hT]; exact fc.integrableOn_Icc)
      rwa [uIcc_of_le hT] at this
    · intro x hx
      have hco : ContinuousOn f (Ioo 0 T) := fc.mono Ioo_subset_Icc_self
      have hi : IntervalIntegrable f volume 0 x := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hx.1.le]; exact fc.mono (Icc_subset_Icc_right hx.2.le)
      exact intervalIntegral.integral_hasDerivAt_right hi
        (hco.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hco.continuousAt (isOpen_Ioo.mem_nhds hx))
  obtain ⟨Cc, Cd⟩ := prim _ cc
  obtain ⟨Pc, Pd⟩ := prim _ C.phic
  rw [← hCf] at Cc
  rw [← hPf] at Pc
  replace Cd : ∀ x ∈ Ioo (0:ℝ) T, HasDerivAt Cf (s x ^ 2 / d) x := by rw [hCf]; exact Cd
  replace Pd : ∀ x ∈ Ioo (0:ℝ) T, HasDerivAt Pf (φ x) x := by rw [hPf]; exact Pd
  have C0 : ∀ x ∈ Icc (0:ℝ) T, 0 ≤ Cf x := fun x hx => by
    rw [hCf]; exact intervalIntegral.integral_nonneg hx.1 fun y _ => div_nonneg (sq_nonneg _) dp.le
  have anti : AntitoneOn (fun x => Qf x * Real.exp (-(Cf x)) - Pf x) (Icc 0 t1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (((Qc.mono sub).mul (Cc.mono sub).neg.rexp).sub (Pc.mono sub))
      (f' := fun x => (gg φ s R u x - Zv R u x) * Real.exp (-(Cf x))
        + Qf x * (Real.exp (-(Cf x)) * -(s x ^ 2 / d)) - φ x) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢
      have xT : x ∈ Ioo (0:ℝ) T := ⟨hx.1, lt_of_lt_of_le hx.2 t1I.2⟩
      exact (((Qd x xT).mul ((Cd x xT).neg.exp)).sub (Pd x xT)).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have xI : x ∈ Icc (0:ℝ) t1 := Ioo_subset_Icc_self hx
      have xT : x ∈ Icc (0:ℝ) T := sub xI
      have q0 := nn x xI
      have q1 := le x xI
      have cP : 385 / 1000 * Qf x < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left q1 (by norm_num)) cq
      have g1 := Qg x xT (Qf x) (YQ x xT) cP
      have cmp : s x ^ 2 * Qf x / (4 * (1 - 385 / 1000 * Qf x)) ≤ s x ^ 2 / d * Qf x := by
        rw [hd, div_mul_eq_mul_div (s x ^ 2)]
        refine div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) q0) d0 ?_
        linarith
      have e1 : Real.exp (-(Cf x)) ≤ 1 := Real.exp_le_one_iff.2 (by have := C0 x xT; linarith)
      have e0 := (Real.exp_pos (-(Cf x))).le
      have h2 : gg φ s R u x - Zv R u x - s x ^ 2 / d * Qf x ≤ φ x := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 e0
      have h4 := mul_le_mul_of_nonneg_left e1 (C.phi0 x xT)
      have r : (gg φ s R u x - Zv R u x) * Real.exp (-(Cf x)) + Qf x * (Real.exp (-(Cf x)) * -(s x ^ 2 / d))
          = (gg φ s R u x - Zv R u x - s x ^ 2 / d * Qf x) * Real.exp (-(Cf x)) := by ring
      linarith
  have F1 := anti ⟨le_rfl, t1I.1⟩ ⟨t1I.1, le_rfl⟩ t1I.1
  have z1 : Cf 0 = 0 := by rw [hCf]; exact intervalIntegral.integral_same
  have z2 : Pf 0 = 0 := by rw [hPf]; exact intervalIntegral.integral_same
  simp only [z1, z2, neg_zero, Real.exp_zero, mul_one, sub_zero, Q0, Qt1] at F1
  have P1 : Pf t1 ≤ Ip := by
    refine le_trans ?_ hIp
    rw [hPf]
    exact intervalIntegral.integral_mono_interval le_rfl t1I.1 t1I.2
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun x hx => C.phi0 x (Ioc_subset_Icc_self hx))) ip
  have C1 : Cf t1 ≤ Is / d := by
    have e : Cf t1 = (∫ x in (0:ℝ)..t1, s x ^ 2) / d := by
      rw [hCf]; exact intervalIntegral.integral_div _ _
    rw [e]
    refine div_le_div_of_nonneg_right (le_trans ?_ hIs) dp.le
    refine intervalIntegral.integral_mono_interval le_rfl t1I.1 t1I.2
      (ae_of_all _ fun x => sq_nonneg _) ?_
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact C.sc.pow 2
  have E2 : Real.exp (Cf t1) ≤ Real.exp (Is / d) := Real.exp_le_exp.2 C1
  have F2 : q * Real.exp (-(Cf t1)) ≤ y0 + Ip := by linarith
  have F3 := mul_le_mul_of_nonneg_right F2 (Real.exp_pos (Cf t1)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at F3
  have F4 := mul_le_mul_of_nonneg_left E2 (add_nonneg y00 Ip0)
  rw [← hd] at small
  linarith

lemma supply {y0 Rb Ip Is : ℝ} (R0 : 0 ≤ Rb) (cR : 385 / 1000 * Rb < 1) (hIp : ∫ x in (0:ℝ)..T, φ x ≤ Ip)
    (hIs : ∫ x in (0:ℝ)..T, s x ^ 2 ≤ Is) (hy : Yh h ≤ y0)
    (bar : ∀ t ∈ Icc (0:ℝ) T, Yh h + ∫ x in (0:ℝ)..t, (gg φ s R u x - Zv R u x) < Rb) :
    ∫ x in (0:ℝ)..T, x0 (u x) ^ 2
      ≤ 2 * Rb * (2 / (1 - 385 / 1000 * Rb) * (y0 + Ip + Rb * Is / (2 * (1 - 385 / 1000 * Rb)))) + 8 * Is := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 1 - 385 / 1000 * Rb := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; linarith
  rw [← hd]
  have ip : IntervalIntegrable φ volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact C.phic
  have is2 : IntervalIntegrable (fun x => s x ^ 2) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact C.sc.pow 2
  have iz : IntervalIntegrable (Zv R u) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact Z_cont C Da H hT hu
  have ig : IntervalIntegrable (gg φ s R u) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact g_cont C Da H hT hu
  have Ylt : ∀ x ∈ Icc (0:ℝ) T, Yv R u x ≤ Rb := fun x hx =>
    ((key C Da H hT hu hx).trans_lt (bar x hx)).le
  have gz : ∀ x ∈ Icc (0:ℝ) T, gg φ s R u x - Zv R u x
      ≤ (φ x + Rb / (2 * d) * s x ^ 2) - d / 2 * Zv R u x := by
    intro x hx
    have y0' := Y_nn R u x
    have z0 := Z_nn R u x
    have yz := mul_le_mul_of_nonneg_right (Ylt x hx) z0
    have s1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt yz) (C.s0 x hx)
    have k := mul_le_mul_of_nonneg_left yz (by norm_num : (0:ℝ) ≤ 385 / 1000)
    have g2 := am (a := s x) (δ := d / 2) (Q := Rb) (by positivity) R0 z0
    have a2 : s x ^ 2 * Rb / (4 * (d / 2)) = Rb / (2 * d) * s x ^ 2 := by field_simp; ring
    rw [a2] at g2
    have w : d * Zv R u x = Zv R u x - 385 / 1000 * (Rb * Zv R u x) := by rw [hd]; ring
    unfold gg
    linarith
  have Zint : ∫ x in (0:ℝ)..T, Zv R u x ≤ 2 / d * (y0 + Ip + Rb * Is / (2 * d)) := by
    have q := (Y_nn R u T).trans (key C Da H hT hu ⟨hT, le_rfl⟩)
    have ir : IntervalIntegrable (fun x => φ x + Rb / (2 * d) * s x ^ 2) volume 0 T := ip.add (is2.const_mul _)
    have mono := intervalIntegral.integral_mono_on hT (ig.sub iz) (ir.sub (iz.const_mul (d / 2))) gz
    rw [intervalIntegral.integral_sub ir (iz.const_mul (d / 2)),
      intervalIntegral.integral_add ip (is2.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at mono
    have h' := mul_le_mul_of_nonneg_left hIs (div_nonneg R0 (by positivity) : (0:ℝ) ≤ Rb / (2 * d))
    have e : Rb / (2 * d) * Is = Rb * Is / (2 * d) := by ring
    have l : d / 2 * (∫ x in (0:ℝ)..T, Zv R u x) ≤ y0 + Ip + Rb * Is / (2 * d) := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ d0]
    linarith
  have pt : ∀ x ∈ Icc (0:ℝ) T, x0 (u x) ^ 2 ≤ 2 * Rb * Zv R u x + 8 * s x ^ 2 := by
    intro x hx
    obtain ⟨sb, se, sy⟩ := v_sum C Da H hT hu hx
    have vm := (v_facts C Da H hT hu hx).2.2
    have sR := se_R C Da H hT hu hx
    have eu : u x = V R u x + R x := by unfold V; rw [sub_add_cancel]
    have y0' := Y_nn R u x
    have z0 := Z_nn R u x
    have h1 : x0 (u x) ≤ Real.sqrt (Yv R u x * Zv R u x) + 2 * s x := by
      have seu : Summable (em (u x)) := by rw [eu]; exact se_add se sR
      have le : ∀ k, em (u x) k ≤ em (V R u x) k + em (R x) k := fun k => by
        have e : u x k = V R u x k + R x k := by rw [← Pi.add_apply, ← eu]
        rw [← norm_vE, ← norm_vE, ← norm_vE, e, vE_add]
        exact norm_add_le _ _
      have h' := seu.tsum_le_tsum le (se.add sR)
      rw [se.tsum_add sR] at h'
      have v := V_le vm sy sb
      change _ ≤ Real.sqrt (Yv R u x * Zv R u x) at v
      have w := C.wiener x hx
      show ∑' k, em (u x) k ≤ _
      linarith
    have n : 0 ≤ x0 (u x) := tsum_nonneg fun k => Jacobs.Geometry.HighSelf.em_nn _ _
    have h2 := pow_le_pow_left₀ n h1 2
    have s' := Real.sq_sqrt (mul_nonneg y0' z0)
    have yz := mul_le_mul_of_nonneg_right (Ylt x hx) z0
    nlinarith [sq_nonneg (Real.sqrt (Yv R u x * Zv R u x) - 2 * s x)]
  have ix : IntervalIntegrable (fun x => x0 (u x) ^ 2) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]
    exact (x0_cont hT hu (data_sum Da H)).pow 2
  have mono := intervalIntegral.integral_mono_on hT ix
    ((iz.const_mul (2 * Rb)).add (is2.const_mul 8)) pt
  rw [intervalIntegral.integral_add (iz.const_mul (2 * Rb)) (is2.const_mul 8),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at mono
  have h1 := mul_le_mul_of_nonneg_left Zint (by positivity : (0:ℝ) ≤ 2 * Rb)
  linarith

end history

theorem engine_global {a h : Field} (Da : Data a) (H : Data h) {B : ℝ}
    (hB : ∀ T : ℝ, 0 ≤ T → ∀ u : ℝ → Field, MildSolution 2 1 T (a + h) u →
      ∫ x in (0:ℝ)..T, x0 (u x) ^ 2 ≤ B) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T (a + h) u := by
  have Dd := data_sum Da H
  by_cases h0 : a + h = 0
  · have z : uA 0 = (0 : Field) := by
      funext k i
      unfold uA
      split_ifs <;> simp
    rw [h0, ← z]
    exact ⟨fun _ => 0, fun T _ => zero_mild 1 T⟩
  have tp : 0 < Jacobs.Geometry.Transfer.total (a + h) := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
    have m : 0 < modeE (a + h) k := by
      unfold modeE
      refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
      exact pow_pos (norm_pos_iff.2 (by simpa using hi)) 2
    exact lt_of_lt_of_le m ((Jacobs.Geometry.Transfer.summable_modeE (Dd.smooth 2)).le_tsum k
      fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos (a + h)
    (Dd.smooth 2) Dd.div
  have htop : Tstar = ⊤ := global_of_supply_bounded Dd tp hmax
    (fun T T0 TT => hB T T0 u (hmax.mild T T0 TT))
  exact ⟨u, fun T T0 => hmax.mild T T0 (by rw [htop]; exact ENNReal.ofReal_lt_top)⟩

theorem global_weight {a h : Field} (Da : Data a) (H : Data h) {R G : ℝ → Field} {φ s w : ℝ → ℝ}
    (C : ∀ T : ℝ, 0 ≤ T → Ctl T a R G φ s) {y0 K0 K1 Rb : ℝ} (K00 : 0 < K0) (m0 : 0 < mK K0 K1)
    (y00 : 0 ≤ y0) (y0R : y0 < Rb) (cR : 385 / 1000 * Rb < 1) (gap : LL K0 K1 y0 + 1 ≤ LL K0 K1 Rb)
    (wc : Continuous w) (w0 : ∀ x, 0 ≤ w x) (wI : ∀ T : ℝ, 0 ≤ T → ∫ x in (0:ℝ)..T, w x < 1)
    (hp : ∀ x, 0 ≤ x → φ x ≤ K0 * w x) (hs : ∀ x, 0 ≤ x → s x ^ 2 ≤ 4 * K1 * w x) (hy : Yh h ≤ y0) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T (a + h) u := by
  have R0 : 0 ≤ Rb := y00.trans y0R.le
  have K10 : 0 < K1 := by
    have : 0 < 385 / 1000 * K0 := by positivity
    unfold mK at m0; linarith
  refine engine_global Da H (B := 2 * Rb * (2 / (1 - 385 / 1000 * Rb)
    * (y0 + K0 + Rb * (4 * K1) / (2 * (1 - 385 / 1000 * Rb)))) + 8 * (4 * K1)) fun T T0 u hu => ?_
  have c := C T T0
  have iw : IntervalIntegrable w volume 0 T := wc.intervalIntegrable _ _
  have ip : ∫ x in (0:ℝ)..T, φ x ≤ K0 := by
    have i1 : IntervalIntegrable φ volume 0 T := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le T0]; exact c.phic
    have m := intervalIntegral.integral_mono_on T0 i1 (iw.const_mul K0) fun x hx => hp x hx.1
    rw [intervalIntegral.integral_const_mul] at m
    have := mul_le_mul_of_nonneg_left (wI T T0).le K00.le
    linarith
  have is : ∫ x in (0:ℝ)..T, s x ^ 2 ≤ 4 * K1 := by
    have i1 : IntervalIntegrable (fun x => s x ^ 2) volume 0 T := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le T0]; exact c.sc.pow 2
    have m := intervalIntegral.integral_mono_on T0 i1 (iw.const_mul (4 * K1)) fun x hx => hs x hx.1
    rw [intervalIntegral.integral_const_mul] at m
    have := mul_le_mul_of_nonneg_left (wI T T0).le (by positivity : (0:ℝ) ≤ 4 * K1)
    linarith
  exact supply c Da H T0 hu R0 cR ip is hy (barrier_weight c Da H T0 hu K00 m0 y00 y0R cR gap
    wc.continuousOn (fun x _ => w0 x) (wI T T0) (fun x hx => hp x hx.1) (fun x hx => hs x hx.1) hy)

theorem global_gron {a h : Field} (Da : Data a) (H : Data h) {R G : ℝ → Field} {φ s : ℝ → ℝ}
    (C : ∀ T : ℝ, 0 ≤ T → Ctl T a R G φ s) {y0 q Ip Is : ℝ} (q0 : 0 ≤ q) (cq : 385 / 1000 * q < 1)
    (hIp : ∀ T : ℝ, 0 ≤ T → ∫ x in (0:ℝ)..T, φ x ≤ Ip) (hIs : ∀ T : ℝ, 0 ≤ T → ∫ x in (0:ℝ)..T, s x ^ 2 ≤ Is)
    (small : (y0 + Ip) * Real.exp (Is / (4 * (1 - 385 / 1000 * q))) < q) (hy : Yh h ≤ y0) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T (a + h) u := by
  refine engine_global Da H (B := 2 * q * (2 / (1 - 385 / 1000 * q)
    * (y0 + Ip + q * Is / (2 * (1 - 385 / 1000 * q)))) + 8 * Is) fun T T0 u hu => ?_
  have c := C T T0
  exact supply c Da H T0 hu q0 cq (hIp T T0) (hIs T T0) hy
    (barrier_gron c Da H T0 hu cq (hIp T T0) (hIs T T0) small hy)

end Jacobs.Geometry.SharpEngine

#print axioms Jacobs.Geometry.SharpEngine.cross_le
#print axioms Jacobs.Geometry.SharpEngine.key
#print axioms Jacobs.Geometry.SharpEngine.barrier_weight
#print axioms Jacobs.Geometry.SharpEngine.barrier_gron
#print axioms Jacobs.Geometry.SharpEngine.global_weight
#print axioms Jacobs.Geometry.SharpEngine.global_gron
