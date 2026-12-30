import E37P65_Pair_v1
import E37P64_Toll_v1
import E37P34_Synth_v1
import OpenObligations.K5.Maximal
import OpenObligations.Split.Scaling

set_option autoImplicit false
set_option linter.all false

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation Jacobs.Geometry.Climb
open Jacobs.Geometry.HighSelf (em rho be dotm)
open Jacobs.Geometry.Pair (C3 pr pairv Tp)
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Cyclic

local notation "⟪" x ", " y "⟫" => inner ℂ x y

def vE (w : Vec) : C3 := WithLp.toLp 2 w
def kv (k : Mode) : C3 := WithLp.toLp 2 (fun i => ((k i : ℤ) : ℂ))

@[simp] lemma vE_apply (w : Vec) (i : Fin 3) : vE w i = w i := rfl
@[simp] lemma kv_apply (k : Mode) (i : Fin 3) : kv k i = ((k i : ℤ) : ℂ) := rfl
lemma vE_add (a b : Vec) : vE (a + b) = vE a + vE b := rfl

lemma norm_vE (f : Field) (k : Mode) : ‖vE (f k)‖ = em f k := by
  unfold Jacobs.Geometry.HighSelf.em modeE
  rw [EuclideanSpace.norm_eq]; rfl

lemma em0 {f : Field} (h : f 0 = 0) : em f 0 = 0 := by
  rw [← norm_vE, h]; exact norm_zero

lemma norm_kv_sq (k : Mode) : ‖kv k‖ ^ 2 = modeSq k := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold modeSq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kv_apply, Complex.norm_intCast, sq_abs]

lemma rho_kv (k : Mode) : rho k = 2 * π * ‖kv k‖ := by
  rw [Jacobs.Geometry.HighSelf.rho_eq, ← norm_kv_sq, Real.sqrt_sq (norm_nonneg _)]

lemma inner_kv (k : Mode) (w : Vec) : ⟪kv k, vE w⟫ = ∑ i, ((k i : ℤ) : ℂ) * w i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, kv_apply, vE_apply, map_intCast, mul_comm]

lemma inner_kv_kv (p q : Mode) : ⟪kv p, kv q⟫ = ((dotm p q : ℝ) : ℂ) := by
  have h : kv q = vE (fun i => ((q i : ℤ) : ℂ)) := rfl
  rw [h, inner_kv]
  unfold Jacobs.Geometry.HighSelf.dotm
  push_cast; rfl

lemma kv_add (p q : Mode) : kv (p + q) = kv p + kv q := PiLp.ext fun i => by simp
lemma kv_neg (p : Mode) : kv (-p) = -kv p := PiLp.ext fun i => by simp

lemma pr_kv {k : Mode} (hk : k ≠ 0) (w : Vec) : pr (kv k) (vE w) = vE (leray k w) := by
  refine PiLp.ext fun a => ?_
  unfold Jacobs.Geometry.Pair.pr leray
  rw [if_neg hk]
  have e : ((‖kv k‖ : ℝ) : ℂ) ^ 2 = ((modeSq k : ℝ) : ℂ) := by exact_mod_cast norm_kv_sq k
  simp only [PiLp.sub_apply, PiLp.smul_apply, vE_apply, kv_apply, inner_kv, e, smul_eq_mul]

def Tm (f g : Field) (p q : Mode) : ℝ := Tp (kv p) (kv q) (vE (f p)) (vE (g q))

lemma Tm_nn (f g : Field) (p q : Mode) : 0 ≤ Tm f g p q := Jacobs.Geometry.Pair.Tp_nn _ _ _ _

lemma Tm_le (f g : Field) (p q : Mode) : Tm f g p q ≤ em f p * em g q :=
  (Jacobs.Geometry.Pair.Tp_le _ _ _ _).trans_eq (by rw [norm_vE, norm_vE])

lemma Tm_comm (f g : Field) (p q : Mode) : Tm f g p q = Tm g f q p := Jacobs.Geometry.Pair.Tp_comm _ _ _ _

lemma Tp_zero (K L b : C3) : Tp K L 0 b = 0 := by
  unfold Jacobs.Geometry.Pair.Tp Jacobs.Geometry.Pair.pairv Jacobs.Geometry.Pair.pr
  simp

def NN (f g : Field) : ℝ := ∑' z : Mode × Mode, Tm f g z.1 z.2

lemma tsum4 {α : Type} {f a b c d : α → ℝ} (sf : Summable f) (sa : Summable a) (sb : Summable b) (sc : Summable c)
    (sd : Summable d) (h : ∀ x, f x ≤ a x + b x + c x + d x) :
    ∑' x, f x ≤ (∑' x, a x) + (∑' x, b x) + (∑' x, c x) + ∑' x, d x := by
  have l := sf.tsum_le_tsum h (((sa.add sb).add sc).add sd)
  rw [((sa.add sb).add sc).tsum_add sd, (sa.add sb).tsum_add sc, sa.tsum_add sb] at l
  exact l

lemma tsum_two {α : Type} {f g p q : α → ℝ} (sf : Summable f) (sg : Summable g) (sp : Summable p) (sq : Summable q)
    (c : ℝ) (h : ∀ x, f x + g x ≤ c * (p x + q x)) :
    (∑' x, f x) + (∑' x, g x) ≤ c * ((∑' x, p x) + ∑' x, q x) := by
  have l := (sf.add sg).tsum_le_tsum h ((sp.add sq).mul_left c)
  rwa [sf.tsum_add sg, tsum_mul_left, sp.tsum_add sq] at l

lemma sNN {f g : Field} (sf : Summable (em f)) (sg : Summable (em g)) :
    Summable fun z : Mode × Mode => Tm f g z.1 z.2 :=
  Summable.of_nonneg_of_le (fun _ => Tm_nn _ _ _ _) (fun _ => Tm_le _ _ _ _)
    (sf.mul_of_nonneg sg (fun _ => Jacobs.Geometry.HighSelf.em_nn _ _) (fun _ => Jacobs.Geometry.HighSelf.em_nn _ _))

lemma source_le {u : Field} (hd : DivFree u) (se : Summable (em u)) (k : Mode) :
    Real.sqrt (modeE (lerayField (nonlin u)) k) / rho k ≤ (1 / 2) * ∑' j, Tm u u j (k - j) := by
  by_cases hk : k = 0
  · have : rho k = 0 := by rw [hk, Jacobs.Geometry.HighSelf.rho_eq]; simp [modeSq]
    rw [this, div_zero]; exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => Tm_nn _ _ _ _)
  have nk : 0 < ‖kv k‖ := by
    rw [norm_pos_iff]; intro h; apply hk
    funext i
    have := congrArg (fun z : C3 => z i) h
    simpa using this
  obtain ⟨F, hF⟩ : ∃ F : Mode → C3, F = fun j => ⟪kv k, vE (u j)⟫ • vE (u (k - j)) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Mode → C3, H = fun j => ⟪kv k, vE (u (k - j))⟫ • vE (u j) := ⟨_, rfl⟩
  have bound : ∀ j, ‖F j‖ ≤ (‖kv k‖ * ∑' i, em u i) * em u (k - j) := by
    intro j
    rw [hF]
    show ‖⟪kv k, vE (u j)⟫ • vE (u (k - j))‖ ≤ _
    rw [norm_smul, norm_vE]
    refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ?_) (Jacobs.Geometry.HighSelf.em_nn _ _)
    rw [norm_vE]
    exact mul_le_mul_of_nonneg_left (se.le_tsum j fun _ _ => Jacobs.Geometry.HighSelf.em_nn _ _) nk.le
  have sF : Summable F :=
    Summable.of_norm_bounded ((se.comp_injective (Equiv.subLeft k).injective).mul_left _) bound
  have hFH : ∀ j, H j = F (k - j) := fun j => by rw [hF, hH]; simp only [sub_sub_cancel]
  have sH : Summable H := by
    rw [show H = F ∘ (Equiv.subLeft k) from funext hFH]; exact (Equiv.subLeft k).summable_iff.2 sF
  have tHF : ∑' j, H j = ∑' j, F j := by
    rw [tsum_congr hFH]; exact (Equiv.subLeft k).tsum_eq F
  have G : vE (nonlin u k) = (2 * π * Complex.I) • ∑' j, F j := by
    refine PiLp.ext fun a => ?_
    have m := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) a).map_tsum sF
    simp only [PiLp.proj_apply] at m
    rw [PiLp.smul_apply, m, vE_apply, smul_eq_mul]
    unfold nonlin
    congr 1
    refine tsum_congr fun j => ?_
    rw [hF]
    show _ = (⟪kv k, vE (u j)⟫ • vE (u (k - j))) a
    rw [PiLp.smul_apply, vE_apply, smul_eq_mul, inner_kv]
    congr 1
    have e : ∑ i, u j i * (((k - j) i : ℤ) : ℂ)
        = ∑ i, ((k i : ℤ) : ℂ) * u j i - ∑ i, ((j i : ℤ) : ℂ) * u j i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.sub_apply]; push_cast; ring
    rw [e, hd j, sub_zero]
  have conv : vE (nonlin u k) = ((π : ℂ) * Complex.I) • ∑' j, (F j + H j) := by
    rw [G, sF.tsum_add sH, tHF, ← two_smul ℂ (∑' j, F j), smul_smul]
    congr 1; ring
  have e : Real.sqrt (modeE (lerayField (nonlin u)) k) = ‖pr (kv k) (vE (nonlin u k))‖ := by
    rw [pr_kv hk]; exact (norm_vE (lerayField (nonlin u)) k).symm
  have sP : Summable fun j => ‖pr (kv k) (F j + H j)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => (Jacobs.Geometry.Pair.pr_le _ _).trans (norm_add_le _ _)) (sF.norm.add sH.norm)
  have b : ‖pr (kv k) (vE (nonlin u k))‖ ≤ π * ∑' j, ‖pr (kv k) (F j + H j)‖ := by
    rw [conv, Jacobs.Geometry.Pair.pr_smul, norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have m := (Jacobs.Geometry.Pair.prL (kv k)).map_tsum (sF.add sH)
    simp only [Jacobs.Geometry.Pair.prL_apply] at m
    rw [m]; exact norm_tsum_le_tsum_norm sP
  have t : (fun j => Tm u u j (k - j)) = fun j => ‖pr (kv k) (F j + H j)‖ / ‖kv k‖ := by
    funext j
    unfold Tm Jacobs.Geometry.Pair.Tp
    rw [← kv_add, add_sub_cancel, hF, hH]; rfl
  rw [e, t, tsum_div_const, rho_kv, div_le_iff₀ (by positivity)]
  refine b.trans (le_of_eq ?_)
  field_simp

lemma pairsum {f : Field} (se : Summable (em f)) (F : Finset Mode) :
    ∑ k ∈ F, ∑' j, Tm f f j (k - j) ≤ NN f f := by
  let q : Mode × Mode ≃ Mode × Mode :=
    { toFun := fun kj => (kj.2, kj.1 - kj.2), invFun := fun z => (z.1 + z.2, z.1),
      left_inv := fun kj => by simp, right_inv := fun z => by simp }
  have s : Summable fun kj : Mode × Mode => Tm f f kj.2 (kj.1 - kj.2) := q.summable_iff.2 (sNN se se)
  have t : ∑' kj : Mode × Mode, Tm f f kj.2 (kj.1 - kj.2) = NN f f := q.tsum_eq fun z => Tm f f z.1 z.2
  rw [← t, s.tsum_prod]
  exact s.prod.sum_le_tsum F fun k _ => tsum_nonneg fun _ => Tm_nn _ _ _ _

lemma Tm_split (v w : Field) (p q : Mode) :
    Tm (v + w) (v + w) p q ≤ Tm v v p q + Tm v w p q + Tm w v p q + Tm w w p q := by
  unfold Tm Jacobs.Geometry.Pair.Tp
  rw [← add_div, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  obtain ⟨K, hK⟩ : ∃ K, K = kv p + kv q := ⟨_, rfl⟩
  rw [← hK]
  have e : pairv K (vE ((v + w) p)) (vE ((v + w) q))
      = pairv K (vE (v p)) (vE (v q)) + pairv K (vE (v p)) (vE (w q))
        + pairv K (vE (w p)) (vE (v q)) + pairv K (vE (w p)) (vE (w q)) := by
    unfold Jacobs.Geometry.Pair.pairv
    rw [Pi.add_apply, Pi.add_apply, vE_add, vE_add, inner_add_right, inner_add_right]
    simp only [add_smul, smul_add]
    abel
  rw [e, Jacobs.Geometry.Pair.pr_add, Jacobs.Geometry.Pair.pr_add, Jacobs.Geometry.Pair.pr_add]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)

lemma se_add {v w : Field} (sv : Summable (em v)) (sw : Summable (em w)) : Summable (em (v + w)) :=
  Summable.of_nonneg_of_le (fun _ => Jacobs.Geometry.HighSelf.em_nn _ _)
    (fun k => by rw [← norm_vE, ← norm_vE, ← norm_vE, Pi.add_apply, vE_add]; exact norm_add_le _ _) (sv.add sw)

lemma NN_split {v w : Field} (sv : Summable (em v)) (sw : Summable (em w)) :
    NN (v + w) (v + w) ≤ NN v v + 2 * NN v w + NN w w := by
  have swap : NN w v = NN v w := by
    unfold NN
    rw [← (Equiv.prodComm Mode Mode).tsum_eq fun z => Tm v w z.1 z.2]
    exact tsum_congr fun z => Tm_comm w v z.1 z.2
  have S1 := sNN sv sv
  have S2 := sNN sv sw
  have S3 := sNN sw sv
  have S4 := sNN sw sw
  have h : NN (v + w) (v + w) ≤ NN v v + NN v w + NN w v + NN w w :=
    tsum4 (sNN (se_add sv sw) (se_add sv sw)) S1 S2 S3 S4 (fun z => Tm_split v w z.1 z.2)
  rw [swap] at h
  linarith

attribute [local irreducible] Tm

def cj (x : C3) : C3 := WithLp.toLp 2 fun i => star (x i)

lemma norm_cj (x : C3) : ‖cj x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show ‖star (x i)‖ ^ 2 = _
  rw [norm_star]

lemma inner_cj (k : Mode) (x : C3) : ⟪kv k, cj x⟫ = star ⟪kv k, x⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ⟪kv k i, star (x i)⟫ = star ⟪kv k i, x i⟫
  rw [RCLike.inner_apply, RCLike.inner_apply, kv_apply, map_intCast, star_mul']
  simp

lemma cj_pairv (k : Mode) (a b : C3) : cj (pairv (kv k) a (cj b)) = pairv (kv k) b (cj a) := by
  refine PiLp.ext fun i => ?_
  show star (⟪kv k, a⟫ * star (b i) + ⟪kv k, cj b⟫ * a i) = ⟪kv k, b⟫ * star (a i) + ⟪kv k, cj a⟫ * b i
  rw [inner_cj, inner_cj, star_add, star_mul', star_mul', star_star, star_star]
  ring

lemma cj_pr (k : Mode) (x : C3) : cj (pr (kv k) x) = pr (kv k) (cj x) := by
  refine PiLp.ext fun i => ?_
  show star (x i - (⟪kv k, x⟫ / ((‖kv k‖ : ℝ) : ℂ) ^ 2) * ((k i : ℤ) : ℂ))
    = star (x i) - (⟪kv k, cj x⟫ / ((‖kv k‖ : ℝ) : ℂ) ^ 2) * ((k i : ℤ) : ℂ)
  rw [inner_cj]
  simp [Complex.star_def, map_sub, map_mul, map_div₀, map_pow, Complex.conj_ofReal]

lemma flip_kv (p q : Mode) (a b : C3) : Tp (kv p) (-kv q) a (cj b) = Tp (kv q) (-kv p) b (cj a) := by
  have e1 : kv p + -kv q = kv (p - q) := by rw [← kv_neg, ← kv_add, sub_eq_add_neg]
  have e2 : kv q + -kv p = -kv (p - q) := by rw [← e1]; abel
  unfold Jacobs.Geometry.Pair.Tp
  rw [e1, e2, norm_neg]
  congr 1
  have m1 : pairv (-kv (p - q)) b (cj a) = -pairv (kv (p - q)) b (cj a) := by
    unfold Jacobs.Geometry.Pair.pairv
    rw [inner_neg_left, inner_neg_left, neg_smul, neg_smul, neg_add]
  have m2 : ∀ v : C3, pr (-kv (p - q)) v = pr (kv (p - q)) v := fun v => by
    unfold Jacobs.Geometry.Pair.pr
    rw [inner_neg_left, norm_neg, neg_div, neg_smul_neg]
  have m3 : ∀ v : C3, pr (kv (p - q)) (-v) = -pr (kv (p - q)) v := fun v => by
    unfold Jacobs.Geometry.Pair.pr
    rw [inner_neg_right, neg_div, neg_smul]; abel
  rw [m2, m1, m3, norm_neg, ← cj_pairv, ← cj_pr, norm_cj]

lemma NN_vv {v : Field} (hd : DivFree v) (hr : IsRealField v) (h0 : v 0 = 0) (se : Summable (em v))
    (sb : Summable (be v)) (sy : Summable fun k => em v k / rho k) :
    NN v v ≤ 4 / (3 * Real.sqrt 3) * (∑' k, em v k / rho k) * (∑' k, be v k) := by
  have c0 : (0:ℝ) ≤ 4 / (3 * Real.sqrt 3) := by positivity
  have y0 : ∀ k, 0 ≤ em v k / rho k := fun k =>
    div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k)
  have b0 : ∀ k, 0 ≤ be v k := fun k => Jacobs.Geometry.HighSelf.be_nn v k
  have each : ∀ z : Mode × Mode, Tm v v z.1 z.2 + Tm v v z.1 (-z.2)
      ≤ 4 / (3 * Real.sqrt 3) * (be v z.1 * (em v z.2 / rho z.2) + em v z.1 / rho z.1 * be v z.2) := by
    rintro ⟨p, q⟩
    dsimp only
    have rhs0 : 0 ≤ 4 / (3 * Real.sqrt 3) * (be v p * (em v q / rho q) + em v p / rho p * be v q) :=
      mul_nonneg c0 (add_nonneg (mul_nonneg (b0 p) (y0 q)) (mul_nonneg (y0 p) (b0 q)))
    have vE0 : vE (v 0) = 0 := by rw [h0]; rfl
    by_cases hp : p = 0
    · have a : ∀ q', Tm v v p q' = 0 := fun q' => by unfold Tm; rw [hp, vE0]; exact Tp_zero _ _ _
      rw [a, a, add_zero]; exact rhs0
    by_cases hq : q = 0
    · have a : ∀ q', q' = 0 → Tm v v p q' = 0 := fun q' h => by
        rw [Tm_comm]; unfold Tm; rw [h, vE0]; exact Tp_zero _ _ _
      rw [a q hq, a (-q) (by rw [hq, neg_zero]), add_zero]; exact rhs0
    have P0 : 0 < ‖kv p‖ := by
      have := rho_kv p
      have h1 := lt_of_lt_of_le one_pos (rho_ge hp)
      rw [this] at h1
      exact pos_of_mul_pos_right h1 (by positivity)
    have Q0 : 0 < ‖kv q‖ := by
      have := rho_kv q
      have h1 := lt_of_lt_of_le one_pos (rho_ge hq)
      rw [this] at h1
      exact pos_of_mul_pos_right h1 (by positivity)
    have R0 : 0 < modeSq p := by rw [← norm_kv_sq]; positivity
    have S0 : 0 < modeSq q := by rw [← norm_kv_sq]; positivity
    have rp : Jacobs.Geometry.Pair.RealPair (kv p) (kv q) (modeSq p) (modeSq q) (dotm p q) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [inner_kv_kv]; congr 1; unfold Jacobs.Geometry.HighSelf.dotm modeSq
        exact Finset.sum_congr rfl fun i _ => by ring
      · rw [inner_kv_kv]; congr 1; unfold Jacobs.Geometry.HighSelf.dotm modeSq
        exact Finset.sum_congr rfl fun i _ => by ring
      · rw [inner_kv_kv]
      · rw [inner_kv_kv]; congr 1; unfold Jacobs.Geometry.HighSelf.dotm
        exact Finset.sum_congr rfl fun i _ => by ring
    have dv : ∀ m : Mode, ⟪kv m, vE (v m)⟫ = 0 := fun m => by rw [inner_kv]; exact hd m
    have dn : ∀ m : Mode, ⟪kv m, vE (v (-m))⟫ = 0 := fun m => by
      have z := dv (-m)
      rwa [kv_neg, inner_neg_left, neg_eq_zero] at z
    have cjv : ∀ m : Mode, vE (v (-m)) = cj (vE (v m)) := fun m => PiLp.ext fun i => hr m i
    have nc : ∀ m : Mode, ‖vE (v (-m))‖ = ‖vE (v m)‖ := fun m => by rw [cjv, norm_cj]
    have fl : Tp (kv p) (-kv q) (vE (v p)) (vE (v (-q))) = Tp (kv q) (-kv p) (vE (v q)) (vE (v (-p))) := by
      rw [cjv q, cjv p]; exact flip_kv _ _ _ _
    have main := Jacobs.Geometry.Pair.paired_le rp R0 S0 (dv p) (dv q) (dn p) (dn q) (nc p) (nc q) fl
    have e : Tp (kv p) (-kv q) (vE (v p)) (vE (v (-q))) = Tm v v p (-q) := by unfold Tm; rw [kv_neg]
    have e0 : Tp (kv p) (kv q) (vE (v p)) (vE (v q)) = Tm v v p q := by unfold Tm; rfl
    rw [e, e0, norm_vE, norm_vE] at main
    have sq : Real.sqrt (modeSq p * modeSq q) = ‖kv p‖ * ‖kv q‖ := by
      rw [← norm_kv_sq, ← norm_kv_sq, ← mul_pow, Real.sqrt_sq (by positivity)]
    rw [sq, ← norm_kv_sq, ← norm_kv_sq] at main
    have target : 4 / (3 * Real.sqrt 3) * (be v p * (em v q / rho q) + em v p / rho p * be v q)
        = 4 / (3 * Real.sqrt 3) * (‖kv p‖ ^ 2 + ‖kv q‖ ^ 2) * (em v p * em v q) / (‖kv p‖ * ‖kv q‖) := by
      unfold Jacobs.Geometry.HighSelf.be
      rw [rho_kv, rho_kv]
      have h3 : Real.sqrt 3 ≠ 0 := by positivity
      field_simp
    rw [target, le_div_iff₀ (mul_pos P0 Q0)]
    exact main
  have s1 := sNN se se
  have s2 : Summable fun z : Mode × Mode => Tm v v z.1 (-z.2) :=
    (Equiv.prodCongr (Equiv.refl Mode) (Equiv.neg Mode)).summable_iff.2 s1
  have t2 : ∑' z : Mode × Mode, Tm v v z.1 (-z.2) = NN v v :=
    (Equiv.prodCongr (Equiv.refl Mode) (Equiv.neg Mode)).tsum_eq fun z => Tm v v z.1 z.2
  have P1 : Summable fun z : Mode × Mode => be v z.1 * (em v z.2 / rho z.2) := sb.mul_of_nonneg sy b0 y0
  have P2 : Summable fun z : Mode × Mode => em v z.1 / rho z.1 * be v z.2 := sy.mul_of_nonneg sb y0 b0
  have h := tsum_two s1 s2 P1 P2 _ each
  rw [t2, ← sb.tsum_mul_tsum sy P1, ← sy.tsum_mul_tsum sb P2] at h
  have h' : NN v v + NN v v ≤ 4 / (3 * Real.sqrt 3) * ((∑' k, be v k) * (∑' k, em v k / rho k)
      + (∑' k, em v k / rho k) * ∑' k, be v k) := h
  linarith

lemma NN_vw {v w : Field} (sv : Summable (em v)) (sw : Summable (em w)) :
    NN v w ≤ (∑' k, em v k) * (∑' k, em w k) := by
  have P := sv.mul_of_nonneg sw (fun _ => Jacobs.Geometry.HighSelf.em_nn _ _)
    (fun _ => Jacobs.Geometry.HighSelf.em_nn _ _)
  rw [sv.tsum_mul_tsum sw P]
  exact (sNN sv sw).tsum_le_tsum (fun _ => Tm_le _ _ _ _) P

def mm (x : Fin 3 × Bool) : Mode := Pi.single x.1 (if x.2 then 1 else -1)

def uA (B : ℝ) : Field := fun k a =>
  if k = Pi.single (a + 2) 1 ∨ k = Pi.single (a + 2) (-1) then ((B / 2 : ℝ) : ℂ) else 0

def six : Finset Mode := Finset.univ.image mm

lemma mm_inj : Function.Injective mm := by decide

lemma uA_out {B : ℝ} {k : Mode} (h : k ∉ six) : uA B k = 0 := by
  funext a
  unfold uA
  rw [if_neg]
  · rfl
  rintro (c | c)
  · exact h (Finset.mem_image.2 ⟨(a + 2, true), Finset.mem_univ _, by rw [c]; rfl⟩)
  · exact h (Finset.mem_image.2 ⟨(a + 2, false), Finset.mem_univ _, by rw [c]; rfl⟩)

lemma mm_iff (i a : Fin 3) (b : Bool) :
    (mm (i, b) = Pi.single (a + 2) 1 ∨ mm (i, b) = Pi.single (a + 2) (-1)) ↔ a = i + 1 := by
  revert a i; cases b <;> decide

lemma vE_mm (B : ℝ) (i : Fin 3) (b : Bool) :
    vE (uA B (mm (i, b))) = ((B / 2 : ℝ) : ℂ) • EuclideanSpace.single (i + 1) (1 : ℂ) := by
  refine PiLp.ext fun a => ?_
  rw [vE_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
  unfold uA
  simp only [mm_iff]
  split_ifs <;> simp

lemma em_mm (B : ℝ) (x : Fin 3 × Bool) : em (uA B) (mm x) = |B| / 2 := by
  obtain ⟨i, b⟩ := x
  rw [← norm_vE, vE_mm, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_two]

lemma modeSq_mm (x : Fin 3 × Bool) : modeSq (mm x) = 1 := by
  obtain ⟨i, b⟩ := x
  unfold modeSq mm
  rw [Finset.sum_eq_single i]
  · cases b <;> simp
  · intro j _ h; simp [Pi.single_eq_of_ne h]
  · simp

lemma rho_mm (x : Fin 3 × Bool) : rho (mm x) = 2 * π := by
  rw [Jacobs.Geometry.HighSelf.rho_eq, modeSq_mm, Real.sqrt_one, mul_one]

lemma em_out {B : ℝ} {k : Mode} (h : k ∉ six) : em (uA B) k = 0 := by
  rw [← norm_vE, uA_out h]; exact norm_zero

lemma tsum_six (f : Mode → ℝ) (h : ∀ k ∉ six, f k = 0) : ∑' k, f k = ∑ x : Fin 3 × Bool, f (mm x) := by
  rw [tsum_eq_sum (s := six) h]
  unfold six
  rw [Finset.sum_image fun a _ b _ h => mm_inj h]

lemma se_uA (B : ℝ) : Summable (em (uA B)) := summable_of_ne_finset_zero (s := six) fun _ h => em_out h

lemma sb_uA (B : ℝ) : Summable (be (uA B)) := summable_of_ne_finset_zero (s := six) fun k h => by
  unfold Jacobs.Geometry.HighSelf.be; rw [em_out h, mul_zero]

lemma x0_uA (B : ℝ) : ∑' k, em (uA B) k = 3 * |B| := by
  rw [tsum_six _ (fun k h => em_out h)]
  simp only [em_mm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast; ring

lemma chi_uA (B : ℝ) : ∑' k, em (uA B) k / rho k = 3 * |B| / (2 * π) := by
  rw [tsum_six _ (fun k h => by rw [em_out h, zero_div])]
  simp only [em_mm, rho_mm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul]
  push_cast; ring

theorem outside_paired {B : ℝ} (h : Real.sqrt 3 * π < |B|) :
    3 * Real.sqrt 3 / 2 < ∑' k, em (uA B) k / rho k := by
  rw [chi_uA, div_lt_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

lemma data (B : ℝ) : Data (uA B) where
  smooth r i := summable_of_ne_finset_zero (s := six) fun k h => by simp [uA_out h]
  div k := by
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold uA
    split_ifs with h
    · have n0 : ∀ j : Fin 3, j ≠ j + 2 := by decide
      have n := n0 i
      rcases h with h | h <;> rw [h, Pi.single_eq_of_ne n] <;> simp
    · simp
  real k i := by
    have e : (-k = Pi.single (i + 2) 1 ∨ -k = Pi.single (i + 2) (-1))
        ↔ (k = Pi.single (i + 2) 1 ∨ k = Pi.single (i + 2) (-1)) := by
      rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, ← Pi.single_neg, ← Pi.single_neg, neg_neg, or_comm]
    unfold uA
    simp only [e]
    split_ifs
    · rw [Complex.star_def, Complex.conj_ofReal]
    · rw [star_zero]
  mean := by
    funext a
    unfold uA
    rw [if_neg]
    · rfl
    rintro (c | c) <;> · have := congrFun c (a + 2); simp at this

lemma total_uA (B : ℝ) : Jacobs.Geometry.Transfer.total (uA B) = 3 * B ^ 2 / 2 := by
  unfold Jacobs.Geometry.Transfer.total
  have h : ∀ k ∉ six, modeE (uA B) k = 0 := fun k hk => by
    unfold modeE; rw [uA_out hk]; simp
  rw [tsum_six _ h]
  have e : ∀ x, modeE (uA B) (mm x) = B ^ 2 / 4 := fun x => by
    rw [← Jacobs.Geometry.HighSelf.em_sq, em_mm, div_pow, sq_abs]; norm_num
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast; ring

lemma heat_uA (B t : ℝ) : heat 1 t (uA B) = uA (B * Real.exp (-(4 * π ^ 2 * t))) := by
  funext k a
  unfold heat uA
  split_ifs with h
  · have ms : modeSq k = 1 := by
      rcases h with h | h
      · rw [h]; exact modeSq_mm (a + 2, true)
      · rw [h]; exact modeSq_mm (a + 2, false)
    unfold heatMult waveSq
    rw [ms, ← Complex.ofReal_mul]
    congr 1
    rw [show -(1 * (4 * π ^ 2 * 1) * t) = -(4 * π ^ 2 * t) by ring]; ring
  · simp

lemma modeSq_two {i j : Fin 3} (h : i ≠ j) (b b' : Bool) : modeSq (mm (i, b) + mm (j, b')) = 2 := by
  unfold modeSq mm
  fin_cases i <;> fin_cases j <;> cases b <;> cases b' <;> simp [Fin.sum_univ_three] at h ⊢ <;> norm_num

lemma Tm_uA (B : ℝ) (i j : Fin 3) (b b' : Bool) :
    Tm (uA B) (uA B) (mm (i, b)) (mm (j, b')) ≤ if i = j then 0 else B ^ 2 / 4 / Real.sqrt 2 := by
  unfold Tm
  rw [vE_mm, vE_mm]
  obtain ⟨K, hK⟩ : ∃ K, K = kv (mm (i, b)) + kv (mm (j, b')) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((B / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hc]
  have ip : ∀ l : Fin 3, ⟪K, c • EuclideanSpace.single l (1:ℂ)⟫
      = c * (((mm (i, b) l : ℤ) : ℂ) + ((mm (j, b') l : ℤ) : ℂ)) := by
    intro l
    rw [inner_smul_right, EuclideanSpace.inner_single_right, hK, one_mul, PiLp.add_apply, kv_apply, kv_apply,
      map_add, map_intCast, map_intCast]
  have z : ∀ (i : Fin 3) (b : Bool), mm (i, b) (i + 1) = 0 := fun i b => by
    have n : ∀ j : Fin 3, j + 1 ≠ j := by decide
    exact Pi.single_eq_of_ne (n i) _
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    have p0 : pairv K (c • EuclideanSpace.single (i + 1) (1:ℂ)) (c • EuclideanSpace.single (i + 1) (1:ℂ)) = 0 := by
      unfold Jacobs.Geometry.Pair.pairv
      rw [ip, z, z]; simp
    unfold Jacobs.Geometry.Pair.Tp
    rw [← hK, p0]
    unfold Jacobs.Geometry.Pair.pr
    simp
  · rw [if_neg h]
    have cs0 : ∀ x y : Fin 3, x ≠ y → (y = x + 1 ∧ x ≠ y + 1) ∨ (y ≠ x + 1 ∧ x = y + 1) := by decide
    have cs := cs0 i j h
    have nK : ‖K‖ = Real.sqrt 2 := by
      have s : ‖K‖ ^ 2 = 2 := by rw [hK, ← kv_add, norm_kv_sq, modeSq_two h]
      rw [← s, Real.sqrt_sq (norm_nonneg _)]
    have nc : ‖c‖ = |B| / 2 := by rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    have sg : ∀ (l : Fin 3) (b : Bool), ‖((mm (l, b) l : ℤ) : ℂ)‖ = 1 := fun l b => by
      unfold mm; cases b <;> simp
    have last : |B| / 2 * (|B| / 2) = B ^ 2 / 4 := by rw [← sq_abs B]; ring
    have np : ‖pairv K (c • EuclideanSpace.single (i + 1) (1:ℂ)) (c • EuclideanSpace.single (j + 1) (1:ℂ))‖
        = B ^ 2 / 4 := by
      unfold Jacobs.Geometry.Pair.pairv
      rw [ip, ip, z i b, z j b']
      simp only [Int.cast_zero, zero_add, add_zero]
      rcases cs with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · have q2 : mm (i, b) (j + 1) = 0 := Pi.single_eq_of_ne (Ne.symm c2) _
        rw [q2, ← c1]
        simp only [Int.cast_zero, mul_zero, zero_smul, add_zero]
        rw [norm_smul, norm_mul, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, sg, mul_one, nc, last]
      · have q1 : mm (j, b') (i + 1) = 0 := Pi.single_eq_of_ne (Ne.symm c1) _
        rw [q1, ← c2]
        simp only [Int.cast_zero, mul_zero, zero_smul, zero_add]
        rw [norm_smul, norm_mul, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, sg, mul_one, nc, last]
    unfold Jacobs.Geometry.Pair.Tp
    rw [← hK, nK]
    exact div_le_div_of_nonneg_right ((Jacobs.Geometry.Pair.pr_le _ _).trans_eq np) (Real.sqrt_nonneg _)

lemma NN_uA (B : ℝ) : NN (uA B) (uA B) ≤ 6 * B ^ 2 / Real.sqrt 2 := by
  have e : NN (uA B) (uA B) = ∑ x : Fin 3 × Bool, ∑ y : Fin 3 × Bool, Tm (uA B) (uA B) (mm x) (mm y) := by
    unfold NN
    rw [tsum_eq_sum (s := six ×ˢ six), Finset.sum_product]
    · unfold six
      rw [Finset.sum_image fun a _ b _ h => mm_inj h]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_image fun a _ b _ h => mm_inj h
    · intro z hz
      rw [Finset.mem_product, not_and_or] at hz
      have zero : ∀ k ∉ six, vE (uA B k) = 0 := fun k hk => by rw [uA_out hk]; rfl
      rcases hz with h | h
      · unfold Tm; rw [zero _ h]; exact Tp_zero _ _ _
      · rw [Tm_comm]; unfold Tm; rw [zero _ h]; exact Tp_zero _ _ _
  rw [e]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Tm_uA B x.1 y.1 x.2 y.2).trans (le_of_eq ?_)
  simp [Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

def aT (A x : ℝ) : ℝ := A * Real.exp (-(4 * π ^ 2 * x))
def vv (A : ℝ) (u : ℝ → Field) (x : ℝ) : Field := u x - uA (aT A x)
def Yv (A : ℝ) (u : ℝ → Field) (x : ℝ) : ℝ := ∑' k, em (vv A u x) k / rho k
def Zv (A : ℝ) (u : ℝ → Field) (x : ℝ) : ℝ := ∑' k, be (vv A u x) k
def gg (A : ℝ) (u : ℝ → Field) (x : ℝ) : ℝ :=
  3 * A ^ 2 / Real.sqrt 2 * Real.exp (-(8 * π ^ 2 * x)) + 3 * |aT A x| * Real.sqrt (Yv A u x * Zv A u x)
    + 2 / (3 * Real.sqrt 3) * (Yv A u x * Zv A u x)

lemma aT_sq (A x : ℝ) : aT A x ^ 2 = A ^ 2 * Real.exp (-(8 * π ^ 2 * x)) := by
  unfold aT
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  congr 2; ring

lemma aT_le (A : ℝ) {x : ℝ} (hx : 0 ≤ x) : |aT A x| ≤ |A| := by
  unfold aT
  rw [abs_mul, Real.abs_exp]
  have : Real.exp (-(4 * π ^ 2 * x)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg (by positivity : (0:ℝ) ≤ 4 * π ^ 2) hx; linarith)
  calc |A| * Real.exp (-(4 * π ^ 2 * x)) ≤ |A| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = |A| := mul_one _

lemma y_le {f : Field} (h0 : f 0 = 0) (k : Mode) : em f k / rho k ≤ em f k := by
  by_cases hk : k = 0
  · rw [hk, em0 h0, zero_div]
  exact div_le_self (Jacobs.Geometry.HighSelf.em_nn _ _) (rho_ge hk)

lemma V_le {f : Field} (h0 : f 0 = 0) (sy : Summable fun k => em f k / rho k) (sb : Summable (be f)) :
    ∑' k, em f k ≤ Real.sqrt ((∑' k, em f k / rho k) * ∑' k, be f k) := by
  have y0 : ∀ k, 0 ≤ em f k / rho k := fun k =>
    div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k)
  have b0 : ∀ k, 0 ≤ be f k := fun k => Jacobs.Geometry.HighSelf.be_nn f k
  refine Real.tsum_le_of_sum_le (fun k => Jacobs.Geometry.HighSelf.em_nn _ _) fun F => ?_
  have h := Real.sum_mul_le_sqrt_mul_sqrt F (fun k => Real.sqrt (em f k / rho k)) (fun k => Real.sqrt (be f k))
  have e : ∀ k, Real.sqrt (em f k / rho k) * Real.sqrt (be f k) = em f k := by
    intro k
    by_cases hk : k = 0
    · rw [hk, em0 h0, zero_div, Real.sqrt_zero, zero_mul]
    have r : rho k ≠ 0 := (lt_of_lt_of_le one_pos (rho_ge hk)).ne'
    rw [← Real.sqrt_mul (y0 k)]
    have : em f k / rho k * be f k = em f k ^ 2 := by
      unfold Jacobs.Geometry.HighSelf.be; field_simp
    rw [this, Real.sqrt_sq (Jacobs.Geometry.HighSelf.em_nn _ _)]
  simp only [e, Real.sq_sqrt (y0 _), Real.sq_sqrt (b0 _)] at h
  refine h.trans ?_
  rw [Real.sqrt_mul (tsum_nonneg y0)]
  exact mul_le_mul (Real.sqrt_le_sqrt (sy.sum_le_tsum F fun k _ => y0 k))
    (Real.sqrt_le_sqrt (sb.sum_le_tsum F fun k _ => b0 k)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

section history

variable {A T : ℝ} {u : ℝ → Field} (hT : 0 ≤ T) (hu : MildSolution 2 1 T (uA A) u)
include hT hu

omit hT in
lemma v_facts {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) : DivFree (vv A u x) ∧ IsRealField (vv A u x) ∧ vv A u x 0 = 0 := by
  have c := cls_along one_pos hu (data A) hx
  refine ⟨fun k => ?_, fun k i => ?_, ?_⟩
  · have a := c.div k
    have b := (data (aT A x)).div k
    simp only [vv, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [a, b, sub_zero]
  · simp only [vv, Pi.sub_apply, star_sub]
    rw [c.real k i, (data (aT A x)).real k i]
  · unfold vv; rw [Pi.sub_apply, c.mean, (data (aT A x)).mean, sub_zero]

omit hT in

lemma v_major : ∃ M : Mode → ℝ, Summable M ∧ (∀ k, 0 ≤ M k) ∧ ∀ x ∈ Icc (0:ℝ) T, ∀ k, be (vv A u x) k ≤ M k := by
  obtain ⟨S, sS, S0, hS⟩ := major hu (data A)
  refine ⟨fun k => S k + be (uA A) k, sS.add (sb_uA A),
    fun k => add_nonneg (S0 k) (Jacobs.Geometry.HighSelf.be_nn _ _), fun x hx k => ?_⟩
  have h1 : em (vv A u x) k ≤ em (u x) k + em (uA (aT A x)) k := by
    rw [← norm_vE, ← norm_vE, ← norm_vE]
    have e : vE (vv A u x k) = vE (u x k) - vE (uA (aT A x) k) := rfl
    rw [e]; exact norm_sub_le _ _
  have h2 : em (uA (aT A x)) k ≤ em (uA A) k := by
    by_cases h : k ∈ six
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 h
      rw [em_mm, em_mm]
      have := aT_le A hx.1
      linarith
    · rw [em_out h, em_out h]
  have h3 := hS x hx k
  have r := Jacobs.Geometry.HighSelf.rho_nn k
  unfold Jacobs.Geometry.HighSelf.be at h3 ⊢
  have := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h2)) r
  linarith

omit hT in
lemma v_sum {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) :
    Summable (be (vv A u x)) ∧ Summable (em (vv A u x)) ∧ Summable fun k => em (vv A u x) k / rho k := by
  obtain ⟨M, sM, _, hM⟩ := v_major hu
  have m := (v_facts hu hx).2.2
  have s1 : Summable (be (vv A u x)) :=
    Summable.of_nonneg_of_le (fun k => Jacobs.Geometry.HighSelf.be_nn _ _) (hM x hx) sM
  have s2 : Summable (em (vv A u x)) :=
    Summable.of_nonneg_of_le (fun k => Jacobs.Geometry.HighSelf.em_nn _ _) (fun k => em_le_be m k) s1
  refine ⟨s1, s2, Summable.of_nonneg_of_le (fun k => ?_) (fun k => y_le m k) s2⟩
  exact div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k)

lemma v_mode_cont (k : Mode) : ContinuousOn (fun x => modeE (vv A u x) k) (Icc 0 T) := by
  unfold modeE
  refine continuousOn_finsetSum _ fun a _ => ?_
  have h2 : Continuous fun x => uA (aT A x) k a := by
    unfold uA
    by_cases h : k = Pi.single (a + 2) 1 ∨ k = Pi.single (a + 2) (-1)
    · simp only [if_pos h]; unfold aT; fun_prop
    · simp only [if_neg h]; exact continuous_const
  exact ((mode_cont hT hu k a).sub h2.continuousOn).norm.pow 2

lemma v_em_cont (k : Mode) : ContinuousOn (fun x => em (vv A u x) k) (Icc 0 T) := (v_mode_cont hT hu k).sqrt

lemma Y_cont : ContinuousOn (Yv A u) (Icc 0 T) := by
  obtain ⟨M, sM, _, hM⟩ := v_major hu
  refine continuousOn_tsum (fun k => (v_em_cont hT hu k).div_const _) sM fun k x hx => ?_
  have m := (v_facts hu hx).2.2
  rw [Real.norm_of_nonneg (div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k))]
  exact (y_le m k).trans ((em_le_be m k).trans (hM x hx k))

lemma Z_cont : ContinuousOn (Zv A u) (Icc 0 T) := by
  obtain ⟨M, sM, _, hM⟩ := v_major hu
  refine continuousOn_tsum (fun k => continuousOn_const.mul (v_em_cont hT hu k)) sM fun k x hx => ?_
  rw [Real.norm_of_nonneg (Jacobs.Geometry.HighSelf.be_nn _ _)]
  exact hM x hx k

omit hT hu in
lemma Y_nn (x : ℝ) : 0 ≤ Yv A u x :=
  tsum_nonneg fun k => div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k)

omit hT hu in
lemma Z_nn (x : ℝ) : 0 ≤ Zv A u x := tsum_nonneg fun k => Jacobs.Geometry.HighSelf.be_nn _ _

lemma g_cont : ContinuousOn (gg A u) (Icc 0 T) := by
  have y := Y_cont hT hu
  have z := Z_cont hT hu
  have e1 : ContinuousOn (fun x : ℝ => Real.exp (-(8 * π ^ 2 * x))) (Icc 0 T) := Continuous.continuousOn (by fun_prop)
  have e2 : ContinuousOn (fun x : ℝ => |aT A x|) (Icc 0 T) := Continuous.continuousOn (by unfold aT; fun_prop)
  unfold gg
  exact ((continuousOn_const.mul e1).add ((continuousOn_const.mul e2).mul (y.mul z).sqrt)).add
    (continuousOn_const.mul (y.mul z))

omit hT in

lemma source_total {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) (F : Finset Mode) :
    ∑ k ∈ F, Real.sqrt (modeE (lerayField (nonlin (u x))) k) / rho k ≤ gg A u x := by
  have c := cls_along one_pos hu (data A) hx
  obtain ⟨sb, se, sy⟩ := v_sum hu hx
  obtain ⟨vd, vr, vm⟩ := v_facts hu hx
  have eu : u x = vv A u x + uA (aT A x) := by unfold vv; rw [sub_add_cancel]
  have seu : Summable (em (u x)) := by rw [eu]; exact se_add se (se_uA _)
  have h1 : ∑ k ∈ F, Real.sqrt (modeE (lerayField (nonlin (u x))) k) / rho k ≤ (1 / 2) * NN (u x) (u x) := by
    refine (Finset.sum_le_sum fun k _ => source_le c.div seu k).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (pairsum seu F) (by norm_num)
  have h2 : NN (u x) (u x) ≤ NN (vv A u x) (vv A u x) + 2 * NN (vv A u x) (uA (aT A x))
      + NN (uA (aT A x)) (uA (aT A x)) := by
    have h := NN_split se (se_uA (aT A x))
    rwa [← eu] at h
  have h3 := NN_vv vd vr vm se sb sy
  have h4 := NN_vw se (se_uA (aT A x))
  rw [x0_uA] at h4
  have h5 := V_le vm sy sb
  have h6 := NN_uA (aT A x)
  rw [aT_sq] at h6
  have h7 := h4.trans (mul_le_mul_of_nonneg_right h5 (by positivity))
  change _ ≤ Real.sqrt (Yv A u x * Zv A u x) * (3 * |aT A x|) at h7
  change _ ≤ 4 / (3 * Real.sqrt 3) * Yv A u x * Zv A u x at h3
  refine h1.trans ?_
  have e : gg A u x = (1 / 2) * (4 / (3 * Real.sqrt 3) * Yv A u x * Zv A u x
      + 2 * (Real.sqrt (Yv A u x * Zv A u x) * (3 * |aT A x|))
      + 6 * (A ^ 2 * Real.exp (-(8 * π ^ 2 * x))) / Real.sqrt 2) := by
    unfold gg; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)

lemma key {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : Yv A u t ≤ ∫ x in (0:ℝ)..t, (gg A u x - Zv A u x) := by
  have t0 : 0 ≤ t := ht.1
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl ht.2
  obtain ⟨M, sM, M0, hM⟩ := v_major hu
  have ig : IntervalIntegrable (gg A u) volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le t0]; exact (g_cont hT hu).mono sub
  have iz : IntervalIntegrable (Zv A u) volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le t0]; exact (Z_cont hT hu).mono sub
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨η, hη⟩ : ∃ η, η = δ / (2 + t) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have ηe : η * (2 + t) = δ := by rw [hη]; exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨F, hF⟩ : ∃ F : Finset Mode, ∑' k, M k - η < ∑ k ∈ F, M k :=
    ((tendsto_order.1 sM.hasSum).1 _ (by linarith)).exists
  obtain ⟨G, hG⟩ : ∃ G : Finset Mode, G = F.erase 0 := ⟨_, rfl⟩
  have rpos : ∀ k ∈ G, 0 < rho k := fun k hk => by
    rw [hG] at hk; exact lt_of_lt_of_le one_pos (rho_ge (Finset.mem_erase.1 hk).1)
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ k ∈ G, rho k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ k ∈ G, (rho k)⁻¹ := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; exact Finset.sum_nonneg fun k _ => Jacobs.Geometry.HighSelf.rho_nn k
  have Q0 : 0 ≤ Q := by
    rw [hQ]; exact Finset.sum_nonneg fun k _ => inv_nonneg.2 (Jacobs.Geometry.HighSelf.rho_nn k)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = η / (R * t + Q + 1) := ⟨_, rfl⟩
  have D0 : 0 < R * t + Q + 1 := by positivity
  have ε0 : 0 < ε := by rw [hε]; positivity
  have εe : ε * (R * t + Q) ≤ η := by
    have : ε * (R * t + Q + 1) = η := by rw [hε]; exact div_mul_cancel₀ _ D0.ne'
    nlinarith
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun x => ∑ k ∈ G, Real.sqrt (ε ^ 2 + modeE (vv A u x) k) / rho k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun x => ∑ k ∈ G, rho k * em (vv A u x) k := ⟨_, rfl⟩
  have bc : ContinuousOn b (Icc 0 t) := by
    rw [hb]; exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((v_em_cont hT hu k).mono sub)
  have ib : IntervalIntegrable b volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le t0]; exact bc
  have Φc : ContinuousOn Φ (Icc 0 t) := by
    rw [hΦ]
    exact continuousOn_finsetSum _ fun k _ =>
      ((continuousOn_const.add ((v_mode_cont hT hu k).mono sub)).sqrt).div_const _
  obtain ⟨X, hX⟩ : ∃ X : ℝ → Mode → ℝ, X = fun x k =>
      ∑ a, (lerayField (nonlin (u x)) k a * star (vv A u x k a)).re := ⟨_, rfl⟩
  have dm : ∀ x ∈ Ioo (0:ℝ) T, ∀ k, HasDerivAt (fun s => modeE (vv A u s) k)
      (-(2 * 1) * (waveSq k * modeE (vv A u x) k) - 2 * X x k) x := by
    intro x xo k
    have dv : ∀ a, HasDerivAt (fun s => vv A u s k a)
        (-((waveSq k : ℝ) : ℂ) * vv A u x k a - lerayField (nonlin (u x)) k a) x := by
      intro a
      have d1 := mode_deriv hu k a xo
      have eh : (fun s => uA (aT A s) k a) = fun s => ((heatMult 1 s k : ℝ) : ℂ) * uA A k a := by
        funext s
        unfold aT
        rw [← heat_uA]; rfl
      have d2 : HasDerivAt (fun s => uA (aT A s) k a) (-((waveSq k : ℝ) : ℂ) * uA (aT A x) k a) x := by
        have h1 : HasDerivAt (fun s : ℝ => -(1 * waveSq k * s)) (-(1 * waveSq k)) x := by
          simpa only [neg_mul, mul_one] using (hasDerivAt_id' x).const_mul (-(1 * waveSq k))
        have h2 := h1.exp.ofReal_comp.mul_const (uA A k a)
        rw [eh]
        refine h2.congr_deriv ?_
        have ex := congrFun eh x
        rw [ex]
        unfold heatMult
        push_cast; ring
      refine (d1.sub d2).congr_deriv ?_
      simp only [vv, Pi.sub_apply, one_mul]
      ring
    have h : HasDerivAt (fun s => ∑ a, ‖vv A u s k a‖ ^ 2) _ x := HasDerivAt.fun_sum fun a _ => (dv a).norm_sq
    refine h.congr_deriv ?_
    rw [hX]
    unfold modeE
    have each : ∀ a, 2 * inner ℝ (vv A u x k a)
        (-((waveSq k : ℝ) : ℂ) * vv A u x k a - lerayField (nonlin (u x)) k a)
        = -(2 * 1) * (waveSq k * ‖vv A u x k a‖ ^ 2)
          - 2 * (lerayField (nonlin (u x)) k a * star (vv A u x k a)).re := by
      intro a
      rw [Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.star_def]
      ring
    simp only [each]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
    · rw [Finset.mul_sum]
  have xb : ∀ x k, |X x k| ≤ Real.sqrt (modeE (vv A u x) k) * Real.sqrt (modeE (lerayField (nonlin (u x))) k) := by
    intro x k
    rw [hX]
    unfold modeE
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
        |(lerayField (nonlin (u x)) k a * star (vv A u x k a)).re|
          ≤ ‖vv A u x k a‖ * ‖lerayField (nonlin (u x)) k a‖ := fun a _ => by
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_star, mul_comm]
    exact (Finset.sum_le_sum h1).trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  have main := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le t0 Φc
    (g' := fun x => ∑ k ∈ G, (-(2 * 1) * (waveSq k * modeE (vv A u x) k) - 2 * X x k)
      / (2 * Real.sqrt (ε ^ 2 + modeE (vv A u x) k)) / rho k)
    (φ := fun x => gg A u x - b x + ε * R)
    (fun x hx => by
      have xo : x ∈ Ioo (0:ℝ) T := ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩
      rw [hΦ]
      refine (HasDerivAt.fun_sum fun k _ => ?_).hasDerivWithinAt
      have d := (dm x xo k).const_add (ε ^ 2)
      have p : ε ^ 2 + modeE (vv A u x) k ≠ 0 :=
        (add_pos_of_pos_of_nonneg (by positivity) (Finset.sum_nonneg fun a _ => sq_nonneg _)).ne'
      exact (d.sqrt p).div_const _)
    ((((g_cont hT hu).mono sub).sub bc).add continuousOn_const).integrableOn_Icc
    (fun x hx => by
      have xc : x ∈ Icc (0:ℝ) T := sub (Ioo_subset_Icc_self hx)
      have each : ∀ k ∈ G, (-(2 * 1) * (waveSq k * modeE (vv A u x) k) - 2 * X x k)
          / (2 * Real.sqrt (ε ^ 2 + modeE (vv A u x) k)) / rho k
          ≤ Real.sqrt (modeE (lerayField (nonlin (u x))) k) / rho k - rho k * em (vv A u x) k + ε * rho k := by
        intro k hk
        have r := rpos k hk
        rw [← Jacobs.Geometry.HighSelf.rho_sq]
        refine one_mode r ε0 (Finset.sum_nonneg fun a _ => sq_nonneg _)
          (div_nonneg (Real.sqrt_nonneg _) r.le) ((xb x k).trans_eq ?_)
        field_simp
      refine (Finset.sum_le_sum each).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hR]
      have := source_total hu xc G
      have e : b x = ∑ k ∈ G, rho k * em (vv A u x) k := by rw [hb]
      rw [e]; linarith)
  have eI : ∫ x in (0:ℝ)..t, (gg A u x - b x + ε * R)
      = (∫ x in (0:ℝ)..t, gg A u x) - (∫ x in (0:ℝ)..t, b x) + ε * R * t := by
    rw [intervalIntegral.integral_add (ig.sub ib) intervalIntegrable_const, intervalIntegral.integral_sub ig ib,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring
  rw [eI] at main
  have erase : ∀ f : Mode → ℝ, f 0 = 0 → ∑ k ∈ F, f k = ∑ k ∈ G, f k := fun f h => by
    rw [hG, Finset.sum_erase F h]
  have A1 : ∫ x in (0:ℝ)..t, Zv A u x ≤ (∫ x in (0:ℝ)..t, b x) + η * t := by
    have mono := intervalIntegral.integral_mono_on t0 iz (ib.add intervalIntegrable_const) (g := fun x => b x + η)
      fun x hx => by
        have xc := sub hx
        have h := head_le sM (v_sum hu xc).1 (hM x xc) F
        have e : ∑ k ∈ F, be (vv A u x) k = b x := by
          rw [erase _ (by
            show rho 0 * em (vv A u x) 0 = 0
            rw [em0 (v_facts hu xc).2.2, mul_zero]), hb]
          rfl
        rw [e] at h
        show Zv A u x ≤ b x + η
        unfold Zv; linarith
    rw [intervalIntegral.integral_add ib intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at mono
    linarith
  have A2 : Yv A u t ≤ Φ t + η := by
    have m := (v_facts hu ht).2.2
    have h := head_le sM (v_sum hu ht).2.2
      (fun k => (y_le m k).trans ((em_le_be m k).trans (hM t ht k))) F
    have l : ∑ k ∈ F, em (vv A u t) k / rho k ≤ Φ t := by
      rw [erase _ (by show em (vv A u t) 0 / rho 0 = 0; rw [em0 m, zero_div]), hΦ]
      refine Finset.sum_le_sum fun k hk => ?_
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])) (rpos k hk).le
    unfold Yv; linarith
  have A3 : Φ 0 = ε * Q := by
    have v0 : vv A u 0 = 0 := by
      unfold vv aT
      rw [hu.initial, mul_zero, neg_zero, Real.exp_zero, mul_one, sub_self]
    rw [hΦ, hQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    show Real.sqrt (ε ^ 2 + modeE (vv A u 0) k) / rho k = ε * (rho k)⁻¹
    have z : modeE (vv A u 0) k = 0 := by rw [v0]; unfold modeE; simp
    rw [z, add_zero, Real.sqrt_sq ε0.le, div_eq_mul_inv]
  rw [intervalIntegral.integral_sub ig iz]
  have b2 := εe
  nlinarith

omit hT hu in

lemma am {δ a Q Z : ℝ} (δ0 : 0 < δ) (Q0 : 0 ≤ Q) (Z0 : 0 ≤ Z) :
    a * Real.sqrt (Q * Z) ≤ δ * Z + a ^ 2 * Q / (4 * δ) := by
  rw [Real.sqrt_mul Q0]
  have h := sq_nonneg (2 * δ * Real.sqrt Z - a * Real.sqrt Q)
  have q := Real.sq_sqrt Q0
  have z := Real.sq_sqrt Z0
  rw [show δ * Z + a ^ 2 * Q / (4 * δ) = (4 * δ ^ 2 * Z + a ^ 2 * Q) / (4 * δ) by field_simp,
    le_div_iff₀ (by positivity)]
  have e : (2 * δ * Real.sqrt Z - a * Real.sqrt Q) ^ 2
      = 4 * δ ^ 2 * Z + a ^ 2 * Q - a * (Real.sqrt Q * Real.sqrt Z) * (4 * δ) := by
    rw [sub_sq, mul_pow, mul_pow, mul_pow, z, q]; ring
  linarith

omit hT hu in
lemma kappa_le : 2 / (3 * Real.sqrt 3) ≤ (385:ℝ) / 1000 := by
  have s : (1732:ℝ) / 1000 ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  rw [div_le_iff₀ (by positivity)]
  linarith

omit hT hu in
lemma consts {A : ℝ} (hA : |A| ≤ 57 / 10) :
    3 * A ^ 2 / Real.sqrt 2 ≤ 873 / 1000 * (8 * π ^ 2) ∧ 9 * A ^ 2 / 4 ≤ 926 / 1000 * (8 * π ^ 2) := by
  have a2 : A ^ 2 ≤ (57 / 10) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have p := Real.pi_gt_d6
  have p2 : (3.141592:ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) p.le 2
  have s : (1414213:ℝ) / 1000000 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have m := mul_le_mul p2 s (by norm_num) (by positivity)
    norm_num at m a2 ⊢
    nlinarith
  · norm_num at p2 a2 ⊢
    nlinarith

omit hT hu in

lemma logbound : (10062:ℝ) / 10000 ≤ Real.log (1 + (926 / 1000 - 385 / 1000 * (873 / 1000)) * (257 / 100) / (873 / 1000)) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have e1 := Real.exp_one_lt_d9
  have e2 : Real.exp (62 / 10000) ≤ 1 / (1 - 62 / 10000) := by
    rw [le_div_iff₀ (by norm_num)]
    have a := Real.add_one_le_exp (-(62 / 10000) : ℝ)
    have b := mul_le_mul_of_nonneg_left a (Real.exp_pos (62 / 10000)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at b
    linarith
  have s : Real.exp (10062 / 10000) = Real.exp 1 * Real.exp (62 / 10000) := by
    rw [← Real.exp_add]; norm_num
  rw [s]
  exact le_trans (mul_le_mul e1.le e2 (Real.exp_pos _).le (by norm_num)) (by norm_num)

lemma barrier (hA : |A| ≤ 57 / 10) :
    ∀ t ∈ Icc (0:ℝ) T, ∫ x in (0:ℝ)..t, (gg A u x - Zv A u x) < 257 / 100 := by
  obtain ⟨Qf, hQf⟩ : ∃ Qf : ℝ → ℝ, Qf = fun t => ∫ x in (0:ℝ)..t, (gg A u x - Zv A u x) := ⟨_, rfl⟩
  have hc : ContinuousOn (fun x => gg A u x - Zv A u x) (Icc 0 T) := (g_cont hT hu).sub (Z_cont hT hu)
  have Qc : ContinuousOn Qf (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := fun x => gg A u x - Zv A u x) (by rw [uIcc_of_le hT]; exact hc.integrableOn_Icc)
    rw [uIcc_of_le hT] at this
    rwa [hQf]
  intro t ht
  by_contra big
  replace big : 257 / 100 ≤ Qf t := by rw [hQf]; exact not_lt.1 big
  have cl : IsClosed {x | x ∈ Icc (0:ℝ) T ∧ (257:ℝ) / 100 ≤ Qf x} :=
    isClosed_Icc.isClosed_le continuousOn_const Qc
  have cp : IsCompact {x | x ∈ Icc (0:ℝ) T ∧ (257:ℝ) / 100 ≤ Qf x} :=
    isCompact_Icc.of_isClosed_subset cl fun x hx => hx.1
  obtain ⟨t1, ⟨t1I, t1Q⟩, least⟩ := cp.exists_isLeast ⟨t, ht, big⟩
  have sub : Icc (0:ℝ) t1 ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl t1I.2
  have Q0 : Qf 0 = 0 := by rw [hQf]; exact intervalIntegral.integral_same
  have le : ∀ x ∈ Icc (0:ℝ) t1, Qf x ≤ 257 / 100 := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with h | h
    · obtain ⟨y, hy, ey⟩ := intermediate_value_Icc t1I.1 (Qc.mono sub)
        (show (257:ℝ) / 100 ∈ Icc (Qf 0) (Qf t1) from ⟨by rw [Q0]; norm_num, t1Q⟩)
      have := least (show y ∈ {x | x ∈ Icc (0:ℝ) T ∧ (257:ℝ) / 100 ≤ Qf x} from ⟨sub hy, ey.symm.le⟩)
      have y1 : y = t1 := le_antisymm hy.2 this
      rw [h, ← y1]; exact ey.le
    · by_contra c
      have := least (show x ∈ {x | x ∈ Icc (0:ℝ) T ∧ (257:ℝ) / 100 ≤ Qf x} from ⟨sub hx, (not_le.1 c).le⟩)
      linarith
  have YQ : ∀ x ∈ Icc (0:ℝ) T, Yv A u x ≤ Qf x := fun x hx => by rw [hQf]; exact key hT hu hx
  have nn : ∀ x ∈ Icc (0:ℝ) t1, 0 ≤ Qf x := fun x hx => (Y_nn x).trans (YQ x (sub hx))
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, c = 385 / 1000 := ⟨_, rfl⟩
  obtain ⟨K0, hK0⟩ : ∃ K : ℝ, K = 873 / 1000 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 926 / 1000 - 385 / 1000 * (873 / 1000) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; norm_num
  have K00 : 0 < K0 := by rw [hK0]; norm_num
  have c0 : 0 < c := by rw [hc']; norm_num
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℝ, L = fun y => -(c * y) / m + (1 + c * K0 / m) / m * Real.log (1 + m * y / K0) := ⟨_, rfl⟩
  obtain ⟨Ff, hFf⟩ : ∃ Ff : ℝ → ℝ, Ff = fun x => L (Qf x) - (1 - Real.exp (-(8 * π ^ 2 * x))) := ⟨_, rfl⟩
  have argpos : ∀ x ∈ Icc (0:ℝ) t1, 0 < 1 + m * Qf x / K0 := fun x hx => by
    have := nn x hx; positivity
  have Fc : ContinuousOn Ff (Icc 0 t1) := by
    have q := Qc.mono sub
    have l : ContinuousOn (fun x => Real.log (1 + m * Qf x / K0)) (Icc 0 t1) :=
      ContinuousOn.log (continuousOn_const.add ((continuousOn_const.mul q).div_const _))
        fun x hx => (argpos x hx).ne'
    have e : ContinuousOn (fun x : ℝ => 1 - Real.exp (-(8 * π ^ 2 * x))) (Icc 0 t1) :=
      Continuous.continuousOn (by fun_prop)
    rw [hFf, hL]
    exact ((((continuousOn_const.mul q).neg.div_const _).add (continuousOn_const.mul l))).sub e
  have anti : AntitoneOn Ff (Icc 0 t1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) Fc
      (f' := fun x => (1 - c * Qf x) / (K0 + m * Qf x) * (gg A u x - Zv A u x)
        - 8 * π ^ 2 * Real.exp (-(8 * π ^ 2 * x))) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢
      have xT : x ∈ Ioo (0:ℝ) T := ⟨hx.1, lt_of_lt_of_le hx.2 t1I.2⟩
      have xI : x ∈ Icc (0:ℝ) t1 := Ioo_subset_Icc_self hx
      have hco : ContinuousOn (fun x => gg A u x - Zv A u x) (Ioo 0 T) := hc.mono Ioo_subset_Icc_self
      have hi : IntervalIntegrable (fun x => gg A u x - Zv A u x) volume 0 x := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hx.1.le]; exact hc.mono (Icc_subset_Icc_right xT.2.le)
      have dQ : HasDerivAt Qf (gg A u x - Zv A u x) x := by
        rw [hQf]
        exact intervalIntegral.integral_hasDerivAt_right hi
          (hco.stronglyMeasurableAtFilter isOpen_Ioo x xT) (hco.continuousAt (isOpen_Ioo.mem_nhds xT))
      have darg : HasDerivAt (fun x => 1 + m * Qf x / K0) (m * (gg A u x - Zv A u x) / K0) x :=
        ((dQ.const_mul m).div_const K0).const_add 1
      have dl := darg.log (argpos x xI).ne'
      have dlin : HasDerivAt (fun x => -(c * Qf x) / m) (-(c * (gg A u x - Zv A u x)) / m) x :=
        (dQ.const_mul c).neg.div_const m
      have de : HasDerivAt (fun x : ℝ => 1 - Real.exp (-(8 * π ^ 2 * x)))
          (8 * π ^ 2 * Real.exp (-(8 * π ^ 2 * x))) x := by
        have h1 : HasDerivAt (fun x : ℝ => -(8 * π ^ 2 * x)) (-(8 * π ^ 2)) x := by
          simpa only [neg_mul, mul_one] using (hasDerivAt_id' x).const_mul (-(8 * π ^ 2))
        exact (h1.exp.const_sub 1).congr_deriv (by ring)
      have d := (dlin.add (dl.const_mul ((1 + c * K0 / m) / m))).sub de
      have eF : Ff = fun x => -(c * Qf x) / m + (1 + c * K0 / m) / m * Real.log (1 + m * Qf x / K0)
          - (1 - Real.exp (-(8 * π ^ 2 * x))) := by rw [hFf, hL]
      rw [eF]
      refine (d.congr_deriv ?_).hasDerivWithinAt
      have q0 := nn x xI
      have p1 : K0 + m * Qf x ≠ 0 := by positivity
      have p2 : 1 + m * Qf x / K0 ≠ 0 := (argpos x xI).ne'
      have p3 : m ≠ 0 := m0.ne'
      have p4 : K0 ≠ 0 := K00.ne'
      field_simp
      ring
    · rw [interior_Icc] at hx
      have xI : x ∈ Icc (0:ℝ) t1 := Ioo_subset_Icc_self hx
      have xT : x ∈ Icc (0:ℝ) T := sub xI
      have q0 := nn x xI
      have q1 := le x xI
      have cq : 0 < 1 - c * Qf x := by rw [hc']; linarith
      have y0 : 0 ≤ Yv A u x := Y_nn x
      have yq := YQ x xT
      have z0 : 0 ≤ Zv A u x := Z_nn x
      have e0 := (Real.exp_pos (-(8 * π ^ 2 * x))).le
      obtain ⟨k0c, k1c⟩ := consts hA
      have g1 : gg A u x ≤ 3 * A ^ 2 / Real.sqrt 2 * Real.exp (-(8 * π ^ 2 * x))
          + 3 * |aT A x| * Real.sqrt (Qf x * Zv A u x) + c * (Qf x * Zv A u x) := by
        unfold gg
        have yz := mul_le_mul_of_nonneg_right yq z0
        have s := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt yz) (by positivity : (0:ℝ) ≤ 3 * |aT A x|)
        have k := mul_le_mul (kappa_le.trans_eq hc'.symm) yz (mul_nonneg y0 z0) c0.le
        linarith
      have g2 := am (a := 3 * |aT A x|) cq q0 z0
      have a2 : (3 * |aT A x|) ^ 2 = 9 * (A ^ 2 * Real.exp (-(8 * π ^ 2 * x))) := by
        rw [mul_pow, sq_abs, aT_sq]; ring
      rw [a2] at g2
      have s0 := mul_le_mul_of_nonneg_right k0c e0
      have s1 : 9 * (A ^ 2 * Real.exp (-(8 * π ^ 2 * x))) * Qf x / (4 * (1 - c * Qf x))
          ≤ 926 / 1000 * (8 * π ^ 2) * Real.exp (-(8 * π ^ 2 * x)) * Qf x / (1 - c * Qf x) := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1c e0) (div_nonneg q0 cq.le)
        have l : 9 * (A ^ 2 * Real.exp (-(8 * π ^ 2 * x))) * Qf x / (4 * (1 - c * Qf x))
            = 9 * A ^ 2 / 4 * Real.exp (-(8 * π ^ 2 * x)) * (Qf x / (1 - c * Qf x)) := by
          field_simp
        have r : 926 / 1000 * (8 * π ^ 2) * Real.exp (-(8 * π ^ 2 * x)) * Qf x / (1 - c * Qf x)
            = 926 / 1000 * (8 * π ^ 2) * Real.exp (-(8 * π ^ 2 * x)) * (Qf x / (1 - c * Qf x)) := by
          rw [mul_div_assoc]
        rw [l, r]; exact h
      have gz : gg A u x - Zv A u x ≤ 8 * π ^ 2 * Real.exp (-(8 * π ^ 2 * x))
          * ((K0 + m * Qf x) / (1 - c * Qf x)) := by
        have r : 8 * π ^ 2 * Real.exp (-(8 * π ^ 2 * x)) * ((K0 + m * Qf x) / (1 - c * Qf x))
            = 873 / 1000 * (8 * π ^ 2) * Real.exp (-(8 * π ^ 2 * x))
              + 926 / 1000 * (8 * π ^ 2) * Real.exp (-(8 * π ^ 2 * x)) * Qf x / (1 - c * Qf x) := by
          have e : K0 + m * Qf x = 873 / 1000 * (1 - c * Qf x) + 926 / 1000 * Qf x := by
            rw [hK0, hm, hc']; ring
          rw [e]; field_simp
        rw [r]
        have zz : (1 - c * Qf x) * Zv A u x = Zv A u x - c * (Qf x * Zv A u x) := by ring
        linarith
      have d0 : 0 ≤ (1 - c * Qf x) / (K0 + m * Qf x) := div_nonneg cq.le (by positivity)
      have h := mul_le_mul_of_nonneg_left gz d0
      have id : (1 - c * Qf x) / (K0 + m * Qf x) * (8 * π ^ 2 * Real.exp (-(8 * π ^ 2 * x))
          * ((K0 + m * Qf x) / (1 - c * Qf x))) = 8 * π ^ 2 * Real.exp (-(8 * π ^ 2 * x)) := by
        have p1 : K0 + m * Qf x ≠ 0 := by positivity
        have p2 : 1 - c * Qf x ≠ 0 := cq.ne'
        field_simp
      rw [id] at h
      linarith
  have F0 : Ff 0 = 0 := by
    rw [hFf, hL]
    simp only [Q0, mul_zero, neg_zero, zero_div, add_zero, Real.log_one, zero_add, Real.exp_zero, sub_self]
  have F1 := anti ⟨le_rfl, t1I.1⟩ ⟨t1I.1, le_rfl⟩ t1I.1
  rw [F0] at F1
  have Qt1 : Qf t1 = 257 / 100 := le_antisymm (le t1 ⟨t1I.1, le_rfl⟩) t1Q
  have L1 : 1 ≤ L (257 / 100) := by
    rw [hL]
    have lb := logbound
    rw [← hm, ← hK0] at lb
    have coef : 0 ≤ (1 + c * K0 / m) / m := by positivity
    have h := mul_le_mul_of_nonneg_left lb coef
    have num : 1 ≤ -(c * (257 / 100)) / m + (1 + c * K0 / m) / m * (10062 / 10000) := by
      rw [hc', hm, hK0]; norm_num
    show 1 ≤ -(c * (257 / 100)) / m + (1 + c * K0 / m) / m * Real.log (1 + m * (257 / 100) / K0)
    linarith
  have e : Ff t1 = L (257 / 100) - (1 - Real.exp (-(8 * π ^ 2 * t1))) := by rw [hFf]; simp only [Qt1]
  rw [e] at F1
  have := Real.exp_pos (-(8 * π ^ 2 * t1))
  linarith

lemma supply (hA : |A| ≤ 57 / 10) :
    ∫ x in (0:ℝ)..T, x0 (u x) ^ 2
      ≤ 2 * (257 / 100) * (2 / (1 - 385 / 1000 * (257 / 100))
          * (3 * A ^ 2 / Real.sqrt 2 + 9 * A ^ 2 * (257 / 100) / (2 * (1 - 385 / 1000 * (257 / 100))))) + 18 * A ^ 2 := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 1 - 385 / 1000 * (257 / 100) := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; norm_num
  rw [← hd]
  obtain ⟨C1, hC1⟩ : ∃ C : ℝ, C = 3 * A ^ 2 / Real.sqrt 2 + 9 * A ^ 2 * (257 / 100) / (2 * d) := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := by rw [hC1]; positivity
  rw [← hC1]
  have eint : ∫ x in (0:ℝ)..T, Real.exp (-(8 * π ^ 2 * x)) ≤ 1 := by
    have k : (1:ℝ) ≤ 8 * π ^ 2 := by
      have := Real.pi_gt_three; nlinarith
    have d1 : ∀ x ∈ uIcc (0:ℝ) T, HasDerivAt (fun x => -Real.exp (-(8 * π ^ 2 * x)) / (8 * π ^ 2))
        (Real.exp (-(8 * π ^ 2 * x))) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ => -(8 * π ^ 2 * x)) (-(8 * π ^ 2)) x := by
        simpa only [neg_mul, mul_one] using (hasDerivAt_id' x).const_mul (-(8 * π ^ 2))
      refine (h1.exp.neg.div_const (8 * π ^ 2)).congr_deriv ?_
      have : (8:ℝ) * π ^ 2 ≠ 0 := by positivity
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d1
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [mul_zero, neg_zero, Real.exp_zero, ← sub_div, div_le_one (by positivity)]
    have := Real.exp_pos (-(8 * π ^ 2 * T))
    linarith
  have iz : IntervalIntegrable (Zv A u) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact Z_cont hT hu
  have ie : IntervalIntegrable (fun x => Real.exp (-(8 * π ^ 2 * x))) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have ig : IntervalIntegrable (gg A u) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact g_cont hT hu
  have Ylt : ∀ x ∈ Icc (0:ℝ) T, Yv A u x ≤ 257 / 100 := fun x hx =>
    ((key hT hu hx).trans_lt (barrier hT hu hA x hx)).le
  have gz : ∀ x ∈ Icc (0:ℝ) T, gg A u x - Zv A u x ≤ C1 * Real.exp (-(8 * π ^ 2 * x)) - d / 2 * Zv A u x := by
    intro x hx
    have y0 : 0 ≤ Yv A u x := Y_nn x
    have z0 : 0 ≤ Zv A u x := Z_nn x
    have yz := mul_le_mul_of_nonneg_right (Ylt x hx) z0
    have g1 : gg A u x ≤ 3 * A ^ 2 / Real.sqrt 2 * Real.exp (-(8 * π ^ 2 * x))
        + 3 * |aT A x| * Real.sqrt (257 / 100 * Zv A u x) + 385 / 1000 * (257 / 100 * Zv A u x) := by
      unfold gg
      have s := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt yz) (by positivity : (0:ℝ) ≤ 3 * |aT A x|)
      have k := mul_le_mul kappa_le yz (mul_nonneg y0 z0) (by norm_num : (0:ℝ) ≤ 385 / 1000)
      linarith
    have g2 := am (a := 3 * |aT A x|) (δ := d / 2) (Q := 257 / 100) (by positivity) (by norm_num) z0
    have a2 : (3 * |aT A x|) ^ 2 * (257 / 100) / (4 * (d / 2))
        = 9 * A ^ 2 * (257 / 100) / (2 * d) * Real.exp (-(8 * π ^ 2 * x)) := by
      rw [mul_pow, sq_abs, aT_sq]; field_simp; ring
    rw [a2] at g2
    have e : C1 * Real.exp (-(8 * π ^ 2 * x)) = 3 * A ^ 2 / Real.sqrt 2 * Real.exp (-(8 * π ^ 2 * x))
        + 9 * A ^ 2 * (257 / 100) / (2 * d) * Real.exp (-(8 * π ^ 2 * x)) := by rw [hC1]; ring
    have w : d * Zv A u x = Zv A u x - 385 / 1000 * (257 / 100 * Zv A u x) := by rw [hd]; ring
    linarith
  have Zint : ∫ x in (0:ℝ)..T, Zv A u x ≤ 2 / d * C1 := by
    have q := (Y_nn (A := A) (u := u) T).trans (key hT hu ⟨hT, le_rfl⟩)
    have mono := intervalIntegral.integral_mono_on hT (ig.sub iz) ((ie.const_mul C1).sub (iz.const_mul (d / 2))) gz
    rw [intervalIntegral.integral_sub (ie.const_mul C1) (iz.const_mul (d / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at mono
    have h := mul_le_mul_of_nonneg_left eint C10
    have l : d / 2 * (∫ x in (0:ℝ)..T, Zv A u x) ≤ C1 := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ d0]
    linarith
  have pt : ∀ x ∈ Icc (0:ℝ) T, x0 (u x) ^ 2
      ≤ 2 * (257 / 100) * Zv A u x + 18 * A ^ 2 * Real.exp (-(8 * π ^ 2 * x)) := by
    intro x hx
    obtain ⟨sb, se, sy⟩ := v_sum hu hx
    have vm := (v_facts hu hx).2.2
    have eu : u x = vv A u x + uA (aT A x) := by unfold vv; rw [sub_add_cancel]
    have y0 : 0 ≤ Yv A u x := Y_nn x
    have z0 : 0 ≤ Zv A u x := Z_nn x
    have h1 : x0 (u x) ≤ Real.sqrt (Yv A u x * Zv A u x) + 3 * |aT A x| := by
      have seu : Summable (em (u x)) := by rw [eu]; exact se_add se (se_uA _)
      have le : ∀ k, em (u x) k ≤ em (vv A u x) k + em (uA (aT A x)) k := fun k => by
        have e : u x k = vv A u x k + uA (aT A x) k := by rw [← Pi.add_apply, ← eu]
        rw [← norm_vE, ← norm_vE, ← norm_vE, e, vE_add]
        exact norm_add_le _ _
      have h := seu.tsum_le_tsum le (se.add (se_uA _))
      rw [se.tsum_add (se_uA _), x0_uA] at h
      have v := V_le vm sy sb
      change _ ≤ Real.sqrt (Yv A u x * Zv A u x) at v
      show ∑' k, em (u x) k ≤ _
      linarith
    have n : 0 ≤ x0 (u x) := tsum_nonneg fun k => Jacobs.Geometry.HighSelf.em_nn _ _
    have h2 := pow_le_pow_left₀ n h1 2
    have s := Real.sq_sqrt (mul_nonneg y0 z0)
    have a2 := aT_sq A x
    have h3 : (3 * |aT A x|) ^ 2 = 9 * (A ^ 2 * Real.exp (-(8 * π ^ 2 * x))) := by
      rw [mul_pow, sq_abs, a2]; ring
    have yz := mul_le_mul_of_nonneg_right (Ylt x hx) z0
    nlinarith [sq_nonneg (Real.sqrt (Yv A u x * Zv A u x) - 3 * |aT A x|)]
  have ix : IntervalIntegrable (fun x => x0 (u x) ^ 2) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]
    exact (x0_cont hT hu (data A)).pow 2
  have mono := intervalIntegral.integral_mono_on hT ix
    ((iz.const_mul (2 * (257 / 100))).add (ie.const_mul (18 * A ^ 2))) pt
  rw [intervalIntegral.integral_add (iz.const_mul (2 * (257 / 100))) (ie.const_mul (18 * A ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at mono
  have h1 := mul_le_mul_of_nonneg_left Zint (by norm_num : (0:ℝ) ≤ 2 * (257 / 100))
  have h2 := mul_le_mul_of_nonneg_left eint (by positivity : (0:ℝ) ≤ 18 * A ^ 2)
  linarith

end history

lemma zero_mild (ν T : ℝ) : MildSolution 2 ν T (uA 0) (fun _ => (0 : Field)) := by
  have z : uA 0 = (0 : Field) := by
    funext k a
    unfold uA
    split_ifs <;> simp
  have n : lerayField (nonlin (0 : Field)) = 0 := by
    funext k
    have h : nonlin (0 : Field) k = 0 := by
      funext a; unfold nonlin; simp
    unfold lerayField
    rw [h]
    unfold leray
    split_ifs
    · rfl
    · funext a; simp
  refine ⟨z.symm, fun _ _ i => ?_, fun _ _ ε hε => ⟨1, one_pos, fun _ _ _ => ?_⟩, fun t _ k => ?_⟩
  · unfold InHsS; simp
  · have : hsNormSq 2 ((0 : Field) - 0) = 0 := by
      unfold hsNormSq hsNormSqS; simp
    rw [this]; exact hε
  · rw [z, n]
    funext a
    simp

theorem cyclic_unit {A : ℝ} (hA : |A| ≤ 57 / 10) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T (uA A) u := by
  by_cases h0 : A = 0
  · subst h0; exact ⟨fun _ => 0, fun T _ => zero_mild 1 T⟩
  have tp : 0 < Jacobs.Geometry.Transfer.total (uA A) := by
    rw [total_uA]; positivity
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos (uA A)
    ((data A).smooth 2) (data A).div
  have htop : Tstar = ⊤ := global_of_supply_bounded (data A) tp hmax
    (fun T T0 TT => supply T0 (hmax.mild T T0 TT) hA)
  exact ⟨u, fun T T0 => hmax.mild T T0 (by rw [htop]; exact ENNReal.ofReal_lt_top)⟩

theorem cyclic_global {ν A : ℝ} (hν : 0 < ν) (hA : |A| ≤ 57 / 10 * ν) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T (uA A) u := by
  have h : |A / ν| ≤ 57 / 10 := by
    rw [abs_div, abs_of_pos hν, div_le_iff₀ hν]; exact hA
  obtain ⟨w, hw⟩ := cyclic_unit h
  refine ⟨fun t => OpenObligations.Torus.Scaling.fscale ν (w (ν * t)), fun T hT => ?_⟩
  have s := OpenObligations.Torus.Scaling.mild_scale_up 2 ν T hν hT (uA (A / ν)) w (hw (ν * T) (mul_nonneg hν.le hT))
  have e : OpenObligations.Torus.Scaling.fscale ν (uA (A / ν)) = uA A := by
    funext k a
    unfold OpenObligations.Torus.Scaling.fscale uA
    split_ifs
    · rw [← Complex.ofReal_mul]; congr 1; field_simp
    · rw [mul_zero]
  rwa [e] at s

theorem synth_uA (A : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    synth (uA A) x a = A * Real.cos (2 * π * x (a + 2)) := by
  obtain ⟨p, hp⟩ : ∃ p : Mode, p = Pi.single (a + 2) 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Mode, q = Pi.single (a + 2) (-1) := ⟨_, rfl⟩
  have pq : p ≠ q := by
    intro h
    have := congrFun h (a + 2)
    rw [hp, hq, Pi.single_eq_same, Pi.single_eq_same] at this
    exact absurd this (by norm_num)
  have out : ∀ k ∉ ({p, q} : Finset Mode), uA A k a
      * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) = 0 := by
    intro k hk
    have : uA A k a = 0 := by
      unfold uA
      rw [if_neg]
      rw [Finset.mem_insert, Finset.mem_singleton, hp, hq] at hk
      exact hk
    rw [this, zero_mul]
  have ph : ∀ s : ℤ, ∑ i, ((Pi.single (a + 2) s : Mode) i : ℂ) * (x i : ℂ) = (s : ℂ) * (x (a + 2) : ℂ) := by
    intro s
    rw [Finset.sum_eq_single (a + 2)]
    · rw [Pi.single_eq_same]
    · intro j _ h; rw [Pi.single_eq_of_ne h]; simp
    · simp
  have vp : uA A p a = ((A / 2 : ℝ) : ℂ) := by unfold uA; rw [if_pos (Or.inl hp)]
  have vq : uA A q a = ((A / 2 : ℝ) : ℂ) := by unfold uA; rw [if_pos (Or.inr hq)]
  show (∑' k : Mode, uA A k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))).re = _
  rw [tsum_eq_sum out, Finset.sum_pair pq, vp, vq]
  rw [hp, hq, ph, ph]
  have c := Complex.two_cos (((2 * π * x (a + 2) : ℝ)) : ℂ)
  have e1 : (2 * π * Complex.I * (((1:ℤ) : ℂ) * (x (a + 2) : ℂ))) = (((2 * π * x (a + 2) : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  have e2 : (2 * π * Complex.I * (((-1:ℤ) : ℂ) * (x (a + 2) : ℂ))) = -(((2 * π * x (a + 2) : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e1, e2, ← mul_add, ← c, ← Complex.ofReal_cos]
  rw [show ((A / 2 : ℝ) : ℂ) * (2 * ((Real.cos (2 * π * x (a + 2)) : ℝ) : ℂ))
      = ((A * Real.cos (2 * π * x (a + 2)) : ℝ) : ℂ) by push_cast; ring]
  exact Complex.ofReal_re _

theorem cyclic_solTorus {ν A : ℝ} (hν : 0 < ν) (hA : |A| ≤ 57 / 10 * ν) :
    Clay.NavierStokes.SolTorus ν (synth (uA A)) Clay.NavierStokes.zeroForce :=
  Jacobs.Geometry.Middle.solTorus_synth_of_global hν (data A) (cyclic_global hν hA)

#print axioms NN_vv
#print axioms NN_uA
#print axioms cyclic_unit
#print axioms cyclic_global
#print axioms synth_uA
#print axioms cyclic_solTorus
#print axioms outside_paired

end Jacobs.Geometry.Cyclic
