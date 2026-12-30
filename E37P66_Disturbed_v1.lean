import E37P65_Cyclic_v1

set_option autoImplicit false
set_option linter.all false

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation Jacobs.Geometry.Climb
open Jacobs.Geometry.HighSelf (em rho be dotm)
open Jacobs.Geometry.Pair (C3 pr pairv Tp)
open Jacobs.Geometry.Cyclic
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Disturbed

def Yh (h : Field) : ℝ := ∑' k, em h k / rho k

lemma Yh_nn (h : Field) : 0 ≤ Yh h :=
  tsum_nonneg fun k => div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k)

lemma data_sum {f g : Field} (Df : Data f) (Dg : Data g) : Data (f + g) where
  smooth r := OpenObligations.Torus.Uniq.inHs_add (Df.smooth r) (Dg.smooth r)
  div k := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [Df.div k, Dg.div k, add_zero]
  real k i := by simp only [Pi.add_apply, star_add]; rw [Df.real k i, Dg.real k i]
  mean := by rw [Pi.add_apply, Df.mean, Dg.mean, add_zero]

lemma dsum (A : ℝ) {h : Field} (H : Data h) : Data (uA A + h) := data_sum (data A) H

lemma data_summable {h : Field} (H : Data h) :
    Summable (be h) ∧ Summable (em h) ∧ Summable fun k => em h k / rho k := by
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos h
    (H.smooth 2) H.div
  have hu := hmax.mild 0 le_rfl (by rw [ENNReal.ofReal_zero]; exact hmax.pos)
  obtain ⟨S, sS, _, hS⟩ := major hu H
  have s1 : Summable (be h) := by
    refine Summable.of_nonneg_of_le (fun k => Jacobs.Geometry.HighSelf.be_nn _ _) (fun k => ?_) sS
    have := hS 0 ⟨le_rfl, le_rfl⟩ k
    rwa [hu.initial] at this
  have s2 : Summable (em h) :=
    Summable.of_nonneg_of_le (fun k => Jacobs.Geometry.HighSelf.em_nn _ _) (fun k => em_le_be H.mean k) s1
  exact ⟨s1, s2, Summable.of_nonneg_of_le (fun k =>
    div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k)) (fun k => y_le H.mean k) s2⟩

def mK (K0 K1 : ℝ) : ℝ := K1 - 385 / 1000 * K0

def LL (K0 K1 y : ℝ) : ℝ :=
  -(385 / 1000 * y) / mK K0 K1 + (1 + 385 / 1000 * K0 / mK K0 K1) / mK K0 K1 * Real.log (1 + mK K0 K1 * y / K0)

lemma LL_mono {K0 K1 : ℝ} (K00 : 0 < K0) (m0 : 0 < mK K0 K1) : MonotoneOn (LL K0 K1) (Icc 0 (1000 / 385)) := by
  have arg : ∀ y ∈ Icc (0:ℝ) (1000 / 385), 0 < 1 + mK K0 K1 * y / K0 := fun y hy => by
    have := div_nonneg (mul_nonneg m0.le hy.1) K00.le
    linarith
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) ?_
    (f' := fun y => (1 - 385 / 1000 * y) / (K0 + mK K0 K1 * y)) (fun y hy => ?_) (fun y hy => ?_)
  · unfold LL
    exact ContinuousOn.add (by fun_prop)
      (continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun y hy => (arg y hy).ne'))
  · rw [interior_Icc] at hy ⊢
    have yI := Ioo_subset_Icc_self hy
    have d1 : HasDerivAt (fun y : ℝ => -(385 / 1000 * y) / mK K0 K1) (-(385 / 1000) / mK K0 K1) y := by
      have q := ((hasDerivAt_id' y).const_mul (-(385 / 1000 : ℝ))).div_const (mK K0 K1)
      simpa only [neg_mul, mul_one] using q
    have d2 : HasDerivAt (fun y : ℝ => 1 + mK K0 K1 * y / K0) (mK K0 K1 / K0) y := by
      simpa only [mul_one] using (((hasDerivAt_id' y).const_mul (mK K0 K1)).div_const K0).const_add 1
    have d := d1.add ((d2.log (arg y yI).ne').const_mul ((1 + 385 / 1000 * K0 / mK K0 K1) / mK K0 K1))
    unfold LL
    refine (d.congr_deriv ?_).hasDerivWithinAt
    have p1 : K0 + mK K0 K1 * y ≠ 0 := (add_pos_of_pos_of_nonneg K00 (mul_nonneg m0.le yI.1)).ne'
    have p2 : 1 + mK K0 K1 * y / K0 ≠ 0 := (arg y yI).ne'
    have p3 := m0.ne'
    have p4 := K00.ne'
    field_simp
    ring
  · rw [interior_Icc] at hy
    have c : 385 / 1000 * y ≤ 1 := by have := hy.2; linarith
    exact div_nonneg (by linarith) (add_pos_of_pos_of_nonneg K00 (mul_nonneg m0.le hy.1.le)).le

lemma gap_of {K0 K1 y0 R lr ly : ℝ} (K00 : 0 < K0) (m0 : 0 < mK K0 K1)
    (hR : lr ≤ Real.log (1 + mK K0 K1 * R / K0)) (hy : Real.log (1 + mK K0 K1 * y0 / K0) ≤ ly)
    (h : -(385 / 1000 * y0) / mK K0 K1 + (1 + 385 / 1000 * K0 / mK K0 K1) / mK K0 K1 * ly + 1
      ≤ -(385 / 1000 * R) / mK K0 K1 + (1 + 385 / 1000 * K0 / mK K0 K1) / mK K0 K1 * lr) :
    LL K0 K1 y0 + 1 ≤ LL K0 K1 R := by
  have coef : 0 ≤ (1 + 385 / 1000 * K0 / mK K0 K1) / mK K0 K1 :=
    div_nonneg (add_nonneg zero_le_one (div_nonneg (by positivity) m0.le)) m0.le
  have a := mul_le_mul_of_nonneg_left hR coef
  have b := mul_le_mul_of_nonneg_left hy coef
  unfold LL
  linarith

structure Test (A y0 K0 K1 R : ℝ) : Prop where
  pos0 : 0 < K0
  mpos : 385 / 1000 * K0 < K1
  k0 : 3 * A ^ 2 / Real.sqrt 2 ≤ K0 * (8 * π ^ 2)
  k1 : 9 * A ^ 2 / 4 ≤ K1 * (8 * π ^ 2)
  y00 : 0 ≤ y0
  y0R : y0 < R
  cR : 385 / 1000 * R < 1
  gap : LL K0 K1 y0 + 1 ≤ LL K0 K1 R

section history

variable {A T : ℝ} {u : ℝ → Field} {h : Field} (H : Data h) (hT : 0 ≤ T) (hu : MildSolution 2 1 T (uA A + h) u)
include H hT hu

omit hT in
lemma w_facts {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) : DivFree (vv A u x) ∧ IsRealField (vv A u x) ∧ vv A u x 0 = 0 := by
  have c := cls_along one_pos hu (dsum A H) hx
  refine ⟨fun k => ?_, fun k i => ?_, ?_⟩
  · have a := c.div k
    have b := (data (aT A x)).div k
    simp only [vv, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [a, b, sub_zero]
  · simp only [vv, Pi.sub_apply, star_sub]
    rw [c.real k i, (data (aT A x)).real k i]
  · unfold vv; rw [Pi.sub_apply, c.mean, (data (aT A x)).mean, sub_zero]

omit hT in

lemma w_major : ∃ M : Mode → ℝ, Summable M ∧ (∀ k, 0 ≤ M k) ∧ ∀ x ∈ Icc (0:ℝ) T, ∀ k, be (vv A u x) k ≤ M k := by
  obtain ⟨S, sS, S0, hS⟩ := major hu (dsum A H)
  refine ⟨fun k => S k + be (uA A) k, sS.add (sb_uA A),
    fun k => add_nonneg (S0 k) (Jacobs.Geometry.HighSelf.be_nn _ _), fun x hx k => ?_⟩
  have h1 : em (vv A u x) k ≤ em (u x) k + em (uA (aT A x)) k := by
    rw [← norm_vE, ← norm_vE, ← norm_vE]
    have e : vE (vv A u x k) = vE (u x k) - vE (uA (aT A x) k) := rfl
    rw [e]; exact norm_sub_le _ _
  have h2 : em (uA (aT A x)) k ≤ em (uA A) k := by
    by_cases h : k ∈ Jacobs.Geometry.Cyclic.six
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
lemma w_sum {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) :
    Summable (be (vv A u x)) ∧ Summable (em (vv A u x)) ∧ Summable fun k => em (vv A u x) k / rho k := by
  obtain ⟨M, sM, _, hM⟩ := w_major H hu
  have m := (w_facts H hu hx).2.2
  have s1 : Summable (be (vv A u x)) :=
    Summable.of_nonneg_of_le (fun k => Jacobs.Geometry.HighSelf.be_nn _ _) (hM x hx) sM
  have s2 : Summable (em (vv A u x)) :=
    Summable.of_nonneg_of_le (fun k => Jacobs.Geometry.HighSelf.em_nn _ _) (fun k => em_le_be m k) s1
  refine ⟨s1, s2, Summable.of_nonneg_of_le (fun k => ?_) (fun k => y_le m k) s2⟩
  exact div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k)

lemma w_mode_cont (k : Mode) : ContinuousOn (fun x => modeE (vv A u x) k) (Icc 0 T) := by
  unfold modeE
  refine continuousOn_finsetSum _ fun a _ => ?_
  have h2 : Continuous fun x => uA (aT A x) k a := by
    unfold uA
    by_cases h : k = Pi.single (a + 2) 1 ∨ k = Pi.single (a + 2) (-1)
    · simp only [if_pos h]; unfold aT; fun_prop
    · simp only [if_neg h]; exact continuous_const
  exact ((mode_cont hT hu k a).sub h2.continuousOn).norm.pow 2

lemma w_em_cont (k : Mode) : ContinuousOn (fun x => em (vv A u x) k) (Icc 0 T) := (w_mode_cont H hT hu k).sqrt

lemma Yw_cont : ContinuousOn (Yv A u) (Icc 0 T) := by
  obtain ⟨M, sM, _, hM⟩ := w_major H hu
  refine continuousOn_tsum (fun k => (w_em_cont H hT hu k).div_const _) sM fun k x hx => ?_
  have m := (w_facts H hu hx).2.2
  rw [Real.norm_of_nonneg (div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k))]
  exact (y_le m k).trans ((em_le_be m k).trans (hM x hx k))

lemma Zw_cont : ContinuousOn (Zv A u) (Icc 0 T) := by
  obtain ⟨M, sM, _, hM⟩ := w_major H hu
  refine continuousOn_tsum (fun k => continuousOn_const.mul (w_em_cont H hT hu k)) sM fun k x hx => ?_
  rw [Real.norm_of_nonneg (Jacobs.Geometry.HighSelf.be_nn _ _)]
  exact hM x hx k

lemma gw_cont : ContinuousOn (gg A u) (Icc 0 T) := by
  have y := Yw_cont H hT hu
  have z := Zw_cont H hT hu
  have e1 : ContinuousOn (fun x : ℝ => Real.exp (-(8 * π ^ 2 * x))) (Icc 0 T) := Continuous.continuousOn (by fun_prop)
  have e2 : ContinuousOn (fun x : ℝ => |aT A x|) (Icc 0 T) := Continuous.continuousOn (by unfold aT; fun_prop)
  unfold gg
  exact ((continuousOn_const.mul e1).add ((continuousOn_const.mul e2).mul (y.mul z).sqrt)).add
    (continuousOn_const.mul (y.mul z))

omit hT in

lemma wsource_total {x : ℝ} (hx : x ∈ Icc (0:ℝ) T) (F : Finset Mode) :
    ∑ k ∈ F, Real.sqrt (modeE (lerayField (nonlin (u x))) k) / rho k ≤ gg A u x := by
  have c := cls_along one_pos hu (dsum A H) hx
  obtain ⟨sb, se, sy⟩ := w_sum H hu hx
  obtain ⟨vd, vr, vm⟩ := w_facts H hu hx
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

lemma wkey {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : Yv A u t ≤ Yh h + ∫ x in (0:ℝ)..t, (gg A u x - Zv A u x) := by
  have t0 : 0 ≤ t := ht.1
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl ht.2
  obtain ⟨M, sM, M0, hM⟩ := w_major H hu
  have ig : IntervalIntegrable (gg A u) volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le t0]; exact (gw_cont H hT hu).mono sub
  have iz : IntervalIntegrable (Zv A u) volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le t0]; exact (Zw_cont H hT hu).mono sub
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
    rw [hb]; exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((w_em_cont H hT hu k).mono sub)
  have ib : IntervalIntegrable b volume 0 t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le t0]; exact bc
  have Φc : ContinuousOn Φ (Icc 0 t) := by
    rw [hΦ]
    exact continuousOn_finsetSum _ fun k _ =>
      ((continuousOn_const.add ((w_mode_cont H hT hu k).mono sub)).sqrt).div_const _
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
    ((((gw_cont H hT hu).mono sub).sub bc).add continuousOn_const).integrableOn_Icc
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
      have := wsource_total H hu xc G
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
        have h := head_le sM (w_sum H hu xc).1 (hM x xc) F
        have e : ∑ k ∈ F, be (vv A u x) k = b x := by
          rw [erase _ (by
            show rho 0 * em (vv A u x) 0 = 0
            rw [em0 (w_facts H hu xc).2.2, mul_zero]), hb]
          rfl
        rw [e] at h
        show Zv A u x ≤ b x + η
        unfold Zv; linarith
    rw [intervalIntegral.integral_add ib intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at mono
    linarith
  have A2 : Yv A u t ≤ Φ t + η := by
    have m := (w_facts H hu ht).2.2
    have h := head_le sM (w_sum H hu ht).2.2
      (fun k => (y_le m k).trans ((em_le_be m k).trans (hM t ht k))) F
    have l : ∑ k ∈ F, em (vv A u t) k / rho k ≤ Φ t := by
      rw [erase _ (by show em (vv A u t) 0 / rho 0 = 0; rw [em0 m, zero_div]), hΦ]
      refine Finset.sum_le_sum fun k hk => ?_
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])) (rpos k hk).le
    unfold Yv; linarith
  have A3 : Φ 0 ≤ ε * Q + Yh h := by
    have v0 : vv A u 0 = h := by
      unfold vv aT
      rw [hu.initial, mul_zero, neg_zero, Real.exp_zero, mul_one, add_sub_cancel_left]
    have sy : Summable fun k => em h k / rho k := by
      have := (w_sum H hu (⟨le_rfl, hT⟩ : (0:ℝ) ∈ Icc (0:ℝ) T)).2.2
      rwa [v0] at this
    have one : ∀ k ∈ G, Real.sqrt (ε ^ 2 + modeE (vv A u 0) k) / rho k ≤ ε * (rho k)⁻¹ + em h k / rho k := by
      intro k hk
      rw [v0]
      have r := rpos k hk
      have m0 : 0 ≤ modeE h k := Finset.sum_nonneg fun a _ => sq_nonneg _
      have s : Real.sqrt (ε ^ 2 + modeE h k) ≤ ε + em h k := by
        have e0 := Jacobs.Geometry.HighSelf.em_nn h k
        have q : em h k ^ 2 = modeE h k := Real.sq_sqrt m0
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith [mul_nonneg ε0.le e0]
      rw [← div_eq_mul_inv, ← add_div]
      exact div_le_div_of_nonneg_right s r.le
    rw [hΦ]
    refine (Finset.sum_le_sum one).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hQ]
    exact add_le_add le_rfl (sy.sum_le_tsum G fun k _ =>
      div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k))
  rw [intervalIntegral.integral_sub ig iz]
  have b2 := εe
  nlinarith

lemma wbarrier {y0 K0 K1 R : ℝ} (C : Test A y0 K0 K1 R) (hy : Yh h ≤ y0) :
    ∀ t ∈ Icc (0:ℝ) T, Yh h + ∫ x in (0:ℝ)..t, (gg A u x - Zv A u x) < R := by
  obtain ⟨Qf, hQf⟩ : ∃ Qf : ℝ → ℝ, Qf = fun t => Yh h + ∫ x in (0:ℝ)..t, (gg A u x - Zv A u x) := ⟨_, rfl⟩
  have hc : ContinuousOn (fun x => gg A u x - Zv A u x) (Icc 0 T) := (gw_cont H hT hu).sub (Zw_cont H hT hu)
  have Qc : ContinuousOn Qf (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := fun x => gg A u x - Zv A u x) (by rw [uIcc_of_le hT]; exact hc.integrableOn_Icc)
    rw [uIcc_of_le hT] at this
    rw [hQf]
    exact continuousOn_const.add this
  intro t ht
  by_contra big
  replace big : R ≤ Qf t := by rw [hQf]; exact not_lt.1 big
  have cl : IsClosed {x | x ∈ Icc (0:ℝ) T ∧ R ≤ Qf x} := isClosed_Icc.isClosed_le continuousOn_const Qc
  have cp : IsCompact {x | x ∈ Icc (0:ℝ) T ∧ R ≤ Qf x} := isCompact_Icc.of_isClosed_subset cl fun x hx => hx.1
  obtain ⟨t1, ⟨t1I, t1Q⟩, least⟩ := cp.exists_isLeast ⟨t, ht, big⟩
  have sub : Icc (0:ℝ) t1 ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl t1I.2
  have Q0 : Qf 0 = Yh h := by rw [hQf]; simp only [intervalIntegral.integral_same, add_zero]
  have Q0R : Qf 0 < R := by rw [Q0]; exact lt_of_le_of_lt hy C.y0R
  have le : ∀ x ∈ Icc (0:ℝ) t1, Qf x ≤ R := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with e | e
    · obtain ⟨y, yI, ey⟩ := intermediate_value_Icc t1I.1 (Qc.mono sub)
        (show R ∈ Icc (Qf 0) (Qf t1) from ⟨Q0R.le, t1Q⟩)
      have := least (show y ∈ {x | x ∈ Icc (0:ℝ) T ∧ R ≤ Qf x} from ⟨sub yI, ey.symm.le⟩)
      have y1 : y = t1 := le_antisymm yI.2 this
      rw [e, ← y1]; exact ey.le
    · by_contra c
      have := least (show x ∈ {x | x ∈ Icc (0:ℝ) T ∧ R ≤ Qf x} from ⟨sub hx, (not_le.1 c).le⟩)
      linarith
  have YQ : ∀ x ∈ Icc (0:ℝ) T, Yv A u x ≤ Qf x := fun x hx => by rw [hQf]; exact wkey H hT hu hx
  have nn : ∀ x ∈ Icc (0:ℝ) t1, 0 ≤ Qf x := fun x hx => (Y_nn x).trans (YQ x (sub hx))
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, c = 385 / 1000 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = mK K0 K1 := ⟨_, rfl⟩
  have me : m = K1 - c * K0 := by rw [hm, hc']; rfl
  have K00 : 0 < K0 := C.pos0
  have c0 : 0 < c := by rw [hc']; norm_num
  have m0 : 0 < m := by rw [me, hc']; have := C.mpos; linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℝ, L = fun y => -(c * y) / m + (1 + c * K0 / m) / m * Real.log (1 + m * y / K0) := ⟨_, rfl⟩
  have eL : ∀ y, L y = LL K0 K1 y := fun y => by rw [hL, hm, hc']; rfl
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
        exact (intervalIntegral.integral_hasDerivAt_right hi
          (hco.stronglyMeasurableAtFilter isOpen_Ioo x xT) (hco.continuousAt (isOpen_Ioo.mem_nhds xT))).const_add _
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
      have cq : 0 < 1 - c * Qf x := by
        have a := mul_le_mul_of_nonneg_left q1 c0.le
        have b : c * R < 1 := by rw [hc']; exact C.cR
        linarith
      have y0' : 0 ≤ Yv A u x := Y_nn x
      have yq := YQ x xT
      have z0 : 0 ≤ Zv A u x := Z_nn x
      have e0 := (Real.exp_pos (-(8 * π ^ 2 * x))).le
      have g1 : gg A u x ≤ 3 * A ^ 2 / Real.sqrt 2 * Real.exp (-(8 * π ^ 2 * x))
          + 3 * |aT A x| * Real.sqrt (Qf x * Zv A u x) + c * (Qf x * Zv A u x) := by
        unfold gg
        have yz := mul_le_mul_of_nonneg_right yq z0
        have s := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt yz) (by positivity : (0:ℝ) ≤ 3 * |aT A x|)
        have k := mul_le_mul (kappa_le.trans_eq hc'.symm) yz (mul_nonneg y0' z0) c0.le
        linarith
      have g2 := am (a := 3 * |aT A x|) cq q0 z0
      have a2 : (3 * |aT A x|) ^ 2 = 9 * (A ^ 2 * Real.exp (-(8 * π ^ 2 * x))) := by
        rw [mul_pow, sq_abs, aT_sq]; ring
      rw [a2] at g2
      have s0 := mul_le_mul_of_nonneg_right C.k0 e0
      have s1 : 9 * (A ^ 2 * Real.exp (-(8 * π ^ 2 * x))) * Qf x / (4 * (1 - c * Qf x))
          ≤ K1 * (8 * π ^ 2) * Real.exp (-(8 * π ^ 2 * x)) * Qf x / (1 - c * Qf x) := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right C.k1 e0) (div_nonneg q0 cq.le)
        have l : 9 * (A ^ 2 * Real.exp (-(8 * π ^ 2 * x))) * Qf x / (4 * (1 - c * Qf x))
            = 9 * A ^ 2 / 4 * Real.exp (-(8 * π ^ 2 * x)) * (Qf x / (1 - c * Qf x)) := by
          field_simp
        have r : K1 * (8 * π ^ 2) * Real.exp (-(8 * π ^ 2 * x)) * Qf x / (1 - c * Qf x)
            = K1 * (8 * π ^ 2) * Real.exp (-(8 * π ^ 2 * x)) * (Qf x / (1 - c * Qf x)) := by
          rw [mul_div_assoc]
        rw [l, r]; exact h
      have gz : gg A u x - Zv A u x ≤ 8 * π ^ 2 * Real.exp (-(8 * π ^ 2 * x))
          * ((K0 + m * Qf x) / (1 - c * Qf x)) := by
        have r : 8 * π ^ 2 * Real.exp (-(8 * π ^ 2 * x)) * ((K0 + m * Qf x) / (1 - c * Qf x))
            = K0 * (8 * π ^ 2) * Real.exp (-(8 * π ^ 2 * x))
              + K1 * (8 * π ^ 2) * Real.exp (-(8 * π ^ 2 * x)) * Qf x / (1 - c * Qf x) := by
          have e : K0 + m * Qf x = K0 * (1 - c * Qf x) + K1 * Qf x := by rw [me]; ring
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
  have F0 : Ff 0 = L (Yh h) := by
    rw [hFf]
    simp only [Q0, mul_zero, neg_zero, Real.exp_zero, sub_self, sub_zero]
  have F1 := anti ⟨le_rfl, t1I.1⟩ ⟨t1I.1, le_rfl⟩ t1I.1
  rw [F0] at F1
  have Qt1 : Qf t1 = R := le_antisymm (le t1 ⟨t1I.1, le_rfl⟩) t1Q
  have e : Ff t1 = L R - (1 - Real.exp (-(8 * π ^ 2 * t1))) := by rw [hFf]; simp only [Qt1]
  rw [e, eL, eL] at F1
  have m0K : 0 < mK K0 K1 := by rw [← hm]; exact m0
  have ymax : y0 ≤ 1000 / 385 := by have a := C.y0R; have b := C.cR; linarith
  have s := LL_mono K00 m0K ⟨Yh_nn h, hy.trans ymax⟩ ⟨C.y00, ymax⟩ hy
  have gap := C.gap
  have := Real.exp_pos (-(8 * π ^ 2 * t1))
  linarith

lemma wsupply {y0 K0 K1 R : ℝ} (C : Test A y0 K0 K1 R) (hy : Yh h ≤ y0) :
    ∫ x in (0:ℝ)..T, x0 (u x) ^ 2
      ≤ 2 * R * (2 / (1 - 385 / 1000 * R)
          * (3 * A ^ 2 / Real.sqrt 2 + 9 * A ^ 2 * R / (2 * (1 - 385 / 1000 * R)) + y0)) + 18 * A ^ 2 := by
  have y00 : 0 ≤ y0 := (Yh_nn h).trans hy
  have R0 : 0 < R := lt_of_le_of_lt y00 C.y0R
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 1 - 385 / 1000 * R := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; have := C.cR; linarith
  rw [← hd]
  obtain ⟨C1, hC1⟩ : ∃ C : ℝ, C = 3 * A ^ 2 / Real.sqrt 2 + 9 * A ^ 2 * R / (2 * d) := ⟨_, rfl⟩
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
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d1 (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [mul_zero, neg_zero, Real.exp_zero, ← sub_div, div_le_one (by positivity)]
    have := Real.exp_pos (-(8 * π ^ 2 * T))
    linarith
  have iz : IntervalIntegrable (Zv A u) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact Zw_cont H hT hu
  have ie : IntervalIntegrable (fun x => Real.exp (-(8 * π ^ 2 * x))) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have ig : IntervalIntegrable (gg A u) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact gw_cont H hT hu
  have Ylt : ∀ x ∈ Icc (0:ℝ) T, Yv A u x ≤ R := fun x hx =>
    ((wkey H hT hu hx).trans_lt (wbarrier H hT hu C hy x hx)).le
  have gz : ∀ x ∈ Icc (0:ℝ) T, gg A u x - Zv A u x ≤ C1 * Real.exp (-(8 * π ^ 2 * x)) - d / 2 * Zv A u x := by
    intro x hx
    have y0' : 0 ≤ Yv A u x := Y_nn x
    have z0 : 0 ≤ Zv A u x := Z_nn x
    have yz := mul_le_mul_of_nonneg_right (Ylt x hx) z0
    have g1 : gg A u x ≤ 3 * A ^ 2 / Real.sqrt 2 * Real.exp (-(8 * π ^ 2 * x))
        + 3 * |aT A x| * Real.sqrt (R * Zv A u x) + 385 / 1000 * (R * Zv A u x) := by
      unfold gg
      have s := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt yz) (by positivity : (0:ℝ) ≤ 3 * |aT A x|)
      have k := mul_le_mul kappa_le yz (mul_nonneg y0' z0) (by norm_num : (0:ℝ) ≤ 385 / 1000)
      linarith
    have g2 := am (a := 3 * |aT A x|) (δ := d / 2) (Q := R) (by positivity) R0.le z0
    have a2 : (3 * |aT A x|) ^ 2 * R / (4 * (d / 2)) = 9 * A ^ 2 * R / (2 * d) * Real.exp (-(8 * π ^ 2 * x)) := by
      rw [mul_pow, sq_abs, aT_sq]; field_simp; ring
    rw [a2] at g2
    have e : C1 * Real.exp (-(8 * π ^ 2 * x)) = 3 * A ^ 2 / Real.sqrt 2 * Real.exp (-(8 * π ^ 2 * x))
        + 9 * A ^ 2 * R / (2 * d) * Real.exp (-(8 * π ^ 2 * x)) := by rw [hC1]; ring
    have w : d * Zv A u x = Zv A u x - 385 / 1000 * (R * Zv A u x) := by rw [hd]; ring
    linarith
  have Zint : ∫ x in (0:ℝ)..T, Zv A u x ≤ 2 / d * (C1 + y0) := by
    have q := (Y_nn (A := A) (u := u) T).trans (wkey H hT hu ⟨hT, le_rfl⟩)
    have mono := intervalIntegral.integral_mono_on hT (ig.sub iz) ((ie.const_mul C1).sub (iz.const_mul (d / 2))) gz
    rw [intervalIntegral.integral_sub (ie.const_mul C1) (iz.const_mul (d / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at mono
    have h' := mul_le_mul_of_nonneg_left eint C10
    have l : d / 2 * (∫ x in (0:ℝ)..T, Zv A u x) ≤ C1 + y0 := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ d0]
    linarith
  have pt : ∀ x ∈ Icc (0:ℝ) T, x0 (u x) ^ 2 ≤ 2 * R * Zv A u x + 18 * A ^ 2 * Real.exp (-(8 * π ^ 2 * x)) := by
    intro x hx
    obtain ⟨sb, se, sy⟩ := w_sum H hu hx
    have vm := (w_facts H hu hx).2.2
    have eu : u x = vv A u x + uA (aT A x) := by unfold vv; rw [sub_add_cancel]
    have y0' : 0 ≤ Yv A u x := Y_nn x
    have z0 : 0 ≤ Zv A u x := Z_nn x
    have h1 : x0 (u x) ≤ Real.sqrt (Yv A u x * Zv A u x) + 3 * |aT A x| := by
      have seu : Summable (em (u x)) := by rw [eu]; exact se_add se (se_uA _)
      have le : ∀ k, em (u x) k ≤ em (vv A u x) k + em (uA (aT A x)) k := fun k => by
        have e : u x k = vv A u x k + uA (aT A x) k := by rw [← Pi.add_apply, ← eu]
        rw [← norm_vE, ← norm_vE, ← norm_vE, e, vE_add]
        exact norm_add_le _ _
      have h' := seu.tsum_le_tsum le (se.add (se_uA _))
      rw [se.tsum_add (se_uA _), x0_uA] at h'
      have v := V_le vm sy sb
      change _ ≤ Real.sqrt (Yv A u x * Zv A u x) at v
      show ∑' k, em (u x) k ≤ _
      linarith
    have n : 0 ≤ x0 (u x) := tsum_nonneg fun k => Jacobs.Geometry.HighSelf.em_nn _ _
    have h2 := pow_le_pow_left₀ n h1 2
    have s := Real.sq_sqrt (mul_nonneg y0' z0)
    have a2 := aT_sq A x
    have h3 : (3 * |aT A x|) ^ 2 = 9 * (A ^ 2 * Real.exp (-(8 * π ^ 2 * x))) := by
      rw [mul_pow, sq_abs, a2]; ring
    have yz := mul_le_mul_of_nonneg_right (Ylt x hx) z0
    nlinarith [sq_nonneg (Real.sqrt (Yv A u x * Zv A u x) - 3 * |aT A x|)]
  have ix : IntervalIntegrable (fun x => x0 (u x) ^ 2) volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]
    exact (x0_cont hT hu (dsum A H)).pow 2
  have mono := intervalIntegral.integral_mono_on hT ix
    ((iz.const_mul (2 * R)).add (ie.const_mul (18 * A ^ 2))) pt
  rw [intervalIntegral.integral_add (iz.const_mul (2 * R)) (ie.const_mul (18 * A ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at mono
  have h1 := mul_le_mul_of_nonneg_left Zint (by positivity : (0:ℝ) ≤ 2 * R)
  have h2 := mul_le_mul_of_nonneg_left eint (by positivity : (0:ℝ) ≤ 18 * A ^ 2)
  linarith

end history

theorem disturbed_unit {A y0 K0 K1 R : ℝ} (C : Test A y0 K0 K1 R) {h : Field} (H : Data h) (hy : Yh h ≤ y0) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T (uA A + h) u := by
  have Dd := dsum A H
  by_cases h0 : uA A + h = 0
  · have z : uA 0 = (0 : Field) := by
      funext k a
      unfold uA
      split_ifs <;> simp
    rw [h0, ← z]
    exact ⟨fun _ => 0, fun T _ => zero_mild 1 T⟩
  have tp : 0 < Jacobs.Geometry.Transfer.total (uA A + h) := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hk
    have m : 0 < modeE (uA A + h) k := by
      unfold modeE
      refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ _, ?_⟩
      exact pow_pos (norm_pos_iff.2 (by simpa using ha)) 2
    exact lt_of_lt_of_le m ((Jacobs.Geometry.Transfer.summable_modeE (Dd.smooth 2)).le_tsum k
      fun j _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos (uA A + h)
    (Dd.smooth 2) Dd.div
  have htop : Tstar = ⊤ := global_of_supply_bounded Dd tp hmax
    (fun T T0 TT => wsupply H T0 (hmax.mild T T0 TT) C hy)
  exact ⟨u, fun T T0 => hmax.mild T T0 (by rw [htop]; exact ENNReal.ofReal_lt_top)⟩

lemma em_scale (c : ℝ) (f : Field) (k : Mode) : em (OpenObligations.Torus.Scaling.fscale c f) k = |c| * em f k := by
  rw [← norm_vE, ← norm_vE]
  have e : vE (OpenObligations.Torus.Scaling.fscale c f k) = (c : ℂ) • vE (f k) := PiLp.ext fun i => by
    simp [vE, OpenObligations.Torus.Scaling.fscale]
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs]

lemma Yh_scale (c : ℝ) (f : Field) : Yh (OpenObligations.Torus.Scaling.fscale c f) = |c| * Yh f := by
  unfold Yh
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [em_scale, mul_div_assoc]

lemma data_scale (c : ℝ) {f : Field} (D : Data f) : Data (OpenObligations.Torus.Scaling.fscale c f) where
  smooth r i := by
    have h := (D.smooth r i : Summable fun k => weight r k ^ 2 * ‖f k i‖ ^ 2).mul_left (|c| ^ 2)
    show Summable fun k => weight r k ^ 2 * ‖OpenObligations.Torus.Scaling.fscale c f k i‖ ^ 2
    refine h.congr fun k => ?_
    unfold OpenObligations.Torus.Scaling.fscale
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    ring
  div k := by
    have e : ∑ i, (k i : ℂ) * OpenObligations.Torus.Scaling.fscale c f k i = (c : ℂ) * ∑ i, (k i : ℂ) * f k i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold OpenObligations.Torus.Scaling.fscale
      ring
    rw [e, D.div k, mul_zero]
  real k i := by
    unfold OpenObligations.Torus.Scaling.fscale
    rw [D.real k i, star_mul']
    congr 1
    exact (Complex.conj_ofReal c).symm
  mean := by
    funext i
    unfold OpenObligations.Torus.Scaling.fscale
    rw [D.mean]
    simp

theorem disturbed_global {ν A y0 K0 K1 R : ℝ} (hν : 0 < ν) (C : Test (A / ν) y0 K0 K1 R) {h : Field}
    (H : Data h) (hy : Yh h ≤ ν * y0) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T (uA A + h) u := by
  have hy' : Yh (OpenObligations.Torus.Scaling.fscale ν⁻¹ h) ≤ y0 := by
    rw [Yh_scale, abs_of_pos (inv_pos.2 hν), inv_mul_le_iff₀ hν]
    exact hy
  obtain ⟨w, hw⟩ := disturbed_unit C (data_scale ν⁻¹ H) hy'
  refine ⟨fun t => OpenObligations.Torus.Scaling.fscale ν (w (ν * t)), fun T hT => ?_⟩
  have s := OpenObligations.Torus.Scaling.mild_scale_up 2 ν T hν hT
    (uA (A / ν) + OpenObligations.Torus.Scaling.fscale ν⁻¹ h) w (hw (ν * T) (mul_nonneg hν.le hT))
  have e : OpenObligations.Torus.Scaling.fscale ν (uA (A / ν) + OpenObligations.Torus.Scaling.fscale ν⁻¹ h)
      = uA A + h := by
    funext k a
    have n : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
    have one : (ν : ℂ) * uA (A / ν) k a = uA A k a := by
      unfold uA
      split_ifs
      · rw [← Complex.ofReal_mul]; congr 1; field_simp
      · rw [mul_zero]
    show (ν : ℂ) * (uA (A / ν) k a + ((ν⁻¹ : ℝ) : ℂ) * h k a) = uA A k a + h k a
    rw [mul_add, one, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ n, one_mul]
  rwa [e] at s

lemma sq_le55 {A : ℝ} (hA : |A| ≤ 11 / 2) :
    3 * A ^ 2 / Real.sqrt 2 ≤ 813 / 1000 * (8 * π ^ 2) ∧ 9 * A ^ 2 / 4 ≤ 863 / 1000 * (8 * π ^ 2) := by
  have a2 : A ^ 2 ≤ (11 / 2) ^ 2 := by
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

lemma log_low {x a s : ℝ} (hx : 0 < x) (e : a = 1 + s) (b : Real.exp s * (2.7182818286:ℝ) ≤ x) :
    a ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le hx, e, Real.exp_add]
  have h := mul_le_mul_of_nonneg_right Real.exp_one_lt_d9.le (Real.exp_pos s).le
  linarith

lemma exp_le_inv {s : ℝ} (hs : s < 1) : Real.exp s ≤ 1 / (1 - s) := by
  rw [le_div_iff₀ (by linarith)]
  have a := Real.add_one_le_exp (-s)
  have b := mul_le_mul_of_nonneg_left a (Real.exp_pos s).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at b
  linarith

lemma log_up {x a : ℝ} (hx : 0 < x) (a0 : 0 ≤ a) (b : x ≤ 1 + a + a ^ 2 / 2 + a ^ 3 / 6) : Real.log x ≤ a := by
  rw [Real.log_le_iff_le_exp hx]
  have h := Real.sum_le_exp_of_nonneg a0 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

theorem test55 {A : ℝ} (hA : |A| ≤ 11 / 2) : Test A (63 / 1000) (813 / 1000) (863 / 1000) (259 / 100) where
  pos0 := by norm_num
  mpos := by norm_num
  k0 := (sq_le55 hA).1
  k1 := (sq_le55 hA).2
  y00 := by norm_num
  y0R := by norm_num
  cR := by norm_num
  gap := by
    have l : (10123:ℝ) / 10000 ≤ Real.log (1 + mK (813 / 1000) (863 / 1000) * (259 / 100) / (813 / 1000)) := by
      refine log_low (s := 123 / 10000) (by unfold mK; norm_num) (by norm_num) ?_
      have h := exp_le_inv (s := 123 / 10000) (by norm_num)
      have m := mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2.7182818286)
      refine m.trans ?_
      unfold mK; norm_num
    have u : Real.log (1 + mK (813 / 1000) (863 / 1000) * (63 / 1000) / (813 / 1000)) ≤ 4174 / 100000 :=
      log_up (by unfold mK; norm_num) (by norm_num) (by unfold mK; norm_num)
    refine gap_of (by norm_num) (by unfold mK; norm_num) l u ?_
    unfold mK; norm_num

lemma abs_scaled {ν A : ℝ} (hν : 0 < ν) (hA : |A| ≤ 11 / 2 * ν) : |A / ν| ≤ 11 / 2 := by
  rw [abs_div, abs_of_pos hν, div_le_iff₀ hν]; exact hA

theorem target_global {ν A : ℝ} (hν : 0 < ν) (hA : |A| ≤ 11 / 2 * ν) {h : Field} (H : Data h)
    (hy : Yh h ≤ ν / 20) : ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T (uA A + h) u :=
  disturbed_global hν (test55 (abs_scaled hν hA)) H (by linarith)

theorem wide_global {ν A : ℝ} (hν : 0 < ν) (hA : |A| ≤ 11 / 2 * ν) {h : Field} (H : Data h)
    (hy : Yh h ≤ 63 * ν / 1000) : ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T (uA A + h) u :=
  disturbed_global hν (test55 (abs_scaled hν hA)) H (by linarith)

theorem target_solTorus {ν A : ℝ} (hν : 0 < ν) (hA : |A| ≤ 11 / 2 * ν) {h : Field} (H : Data h)
    (hy : Yh h ≤ ν / 20) : Clay.NavierStokes.SolTorus ν (synth (uA A + h)) Clay.NavierStokes.zeroForce :=
  Jacobs.Geometry.Middle.solTorus_synth_of_global hν (dsum A H) (target_global hν hA H hy)

theorem wide_solTorus {ν A : ℝ} (hν : 0 < ν) (hA : |A| ≤ 11 / 2 * ν) {h : Field} (H : Data h)
    (hy : Yh h ≤ 63 * ν / 1000) : Clay.NavierStokes.SolTorus ν (synth (uA A + h)) Clay.NavierStokes.zeroForce :=
  Jacobs.Geometry.Middle.solTorus_synth_of_global hν (dsum A H) (wide_global hν hA H hy)

lemma summable_wave {f : Field} (s : Summable (em f)) (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    Summable fun k : Mode => f k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) := by
  refine Summable.of_norm_bounded s fun k => ?_
  have e : (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))
      = ((2 * π * ∑ i, (k i : ℝ) * x i : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one, ← norm_vE]
  exact PiLp.norm_apply_le (vE (f k)) a

theorem target_field (A : ℝ) {h : Field} (H : Data h) (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    synth (uA A + h) x a = A * Real.cos (2 * π * x (a + 2)) + synth h x a := by
  rw [← synth_uA A x a]
  show (∑' k : Mode, (uA A + h) k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))).re
    = (∑' k : Mode, uA A k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))).re
      + (∑' k : Mode, h k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))).re
  rw [← Complex.add_re, ← (summable_wave (se_uA A) x a).tsum_add (summable_wave (data_summable H).2.1 x a)]
  congr 1
  exact tsum_congr fun k => by rw [Pi.add_apply, Pi.add_apply, add_mul]

def hp : Mode := Pi.single 1 2
def hq : Mode := Pi.single 1 (-2)

def hm : Field := fun k a => if a = 0 ∧ (k = hp ∨ k = hq) then ((1 / 4 : ℝ) : ℂ) else 0

lemma pq_ne : hp ≠ hq := by decide
lemma neg_iff (k : Mode) : (-k = hp ∨ -k = hq) ↔ (k = hp ∨ k = hq) := by
  have p : -hp = hq := by decide
  have q : -hq = hp := by decide
  constructor
  · rintro (e | e)
    · right; rw [← p, ← e, neg_neg]
    · left; rw [← q, ← e, neg_neg]
  · rintro (rfl | rfl)
    · right; exact p
    · left; exact q

lemma hm_out {k : Mode} (h : k ∉ ({hp, hq} : Finset Mode)) : hm k = 0 := by
  funext a
  rw [Finset.mem_insert, Finset.mem_singleton] at h
  unfold hm
  rw [if_neg fun c => h c.2]
  rfl

lemma data_hm : Data hm where
  smooth r i := by
    refine summable_of_ne_finset_zero (s := {hp, hq}) fun k hk => ?_
    show weight r k ^ 2 * ‖hm k i‖ ^ 2 = 0
    rw [hm_out hk]
    simp
  div k := by
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold hm
    split_ifs with c
    · obtain ⟨rfl, c⟩ := c
      have z : k 0 = 0 := by rcases c with rfl | rfl <;> decide
      rw [z]; simp
    · rw [mul_zero]
  real k i := by
    unfold hm
    simp only [neg_iff]
    split_ifs
    · exact (Complex.conj_ofReal _).symm
    · rw [star_zero]
  mean := by
    refine hm_out ?_
    decide

lemma em_hm {k : Mode} (h : k = hp ∨ k = hq) : em hm k = 1 / 4 := by
  rw [← norm_vE]
  have e : vE (hm k) = EuclideanSpace.single 0 (((1 / 4 : ℝ)) : ℂ) := by
    refine PiLp.ext fun i => ?_
    show hm k i = _
    unfold hm
    by_cases hi : i = 0
    · rw [if_pos ⟨hi, h⟩, hi]; simp
    · rw [if_neg fun c => hi c.1]; simp [hi]
  rw [e, PiLp.norm_single, Complex.norm_real]
  norm_num

lemma rho_hm {k : Mode} (h : k = hp ∨ k = hq) : rho k = 4 * π := by
  have m : modeSq k = 2 ^ 2 := by
    rcases h with rfl | rfl <;> simp [modeSq, hp, hq, Fin.sum_univ_three, Pi.single_apply] <;> norm_num
  rw [Jacobs.Geometry.HighSelf.rho_eq, m, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem Yh_hm : Yh hm = 1 / (8 * π) := by
  unfold Yh
  have out : ∀ k ∉ ({hp, hq} : Finset Mode), em hm k / rho k = 0 := fun k hk => by
    have z : em hm k = 0 := by
      rw [← norm_vE, hm_out hk, norm_eq_zero]
      exact PiLp.ext fun _ => rfl
    rw [z, zero_div]
  rw [tsum_eq_sum out, Finset.sum_pair pq_ne, em_hm (Or.inl rfl), em_hm (Or.inr rfl), rho_hm (Or.inl rfl),
    rho_hm (Or.inr rfl)]
  field_simp
  ring

theorem Yh_disjoint {A : ℝ} {h : Field} (H : Data h) (off : ∀ k ∈ Jacobs.Geometry.Cyclic.six, h k = 0) :
    Yh (uA A + h) = 3 * |A| / (2 * π) + Yh h := by
  have s1 : Summable fun k => em (uA A) k / rho k :=
    summable_of_ne_finset_zero (s := Jacobs.Geometry.Cyclic.six) fun k hk => by rw [em_out hk, zero_div]
  have e : ∀ k, em (uA A + h) k / rho k = em (uA A) k / rho k + em h k / rho k := by
    intro k
    by_cases hk : k ∈ Jacobs.Geometry.Cyclic.six
    · have z : em h k = 0 := by
        rw [← norm_vE, off k hk, norm_eq_zero]; exact PiLp.ext fun _ => rfl
      have c : em (uA A + h) k = em (uA A) k := by
        unfold Jacobs.Geometry.HighSelf.em modeE
        simp only [Pi.add_apply, off k hk, Pi.zero_apply, add_zero]
      rw [c, z, zero_div, add_zero]
    · have z : em (uA A) k = 0 := em_out hk
      have c : em (uA A + h) k = em h k := by
        unfold Jacobs.Geometry.HighSelf.em modeE
        simp only [Pi.add_apply, uA_out hk, Pi.zero_apply, zero_add]
      rw [c, z, zero_div, zero_add]
  unfold Yh
  rw [tsum_congr e, s1.tsum_add (data_summable H).2.2, chi_uA]

theorem outside_radius {h : Field} (H : Data h) (off : ∀ k ∈ Jacobs.Geometry.Cyclic.six, h k = 0) :
    3 * Real.sqrt 3 / 2 < Yh (uA (11 / 2) + h) := by
  rw [Yh_disjoint H off]
  have a : |(11 / 2 : ℝ)| = 11 / 2 := abs_of_pos (by norm_num)
  rw [a]
  have p := Real.pi_lt_d6
  have s : Real.sqrt 3 ≤ 17321 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have q : (26 / 10 : ℝ) ≤ 3 * (11 / 2) / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]; norm_num at p ⊢; linarith
  have := Yh_nn h
  linarith

lemma hm_off : ∀ k ∈ Jacobs.Geometry.Cyclic.six, hm k = 0 := by
  intro k hk
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hk
  refine hm_out ?_
  revert z
  decide

theorem named_outside : 3 * Real.sqrt 3 / 2 < Yh (uA (11 / 2) + hm) := outside_radius data_hm hm_off

theorem synth_hm (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    synth hm x a = if a = 0 then 1 / 2 * Real.cos (4 * π * x 1) else 0 := by
  show (∑' k : Mode, hm k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))).re = _
  have out : ∀ k ∉ ({hp, hq} : Finset Mode),
      hm k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) = 0 := fun k hk => by
    rw [hm_out hk, Pi.zero_apply, zero_mul]
  rw [tsum_eq_sum out, Finset.sum_pair pq_ne]
  by_cases ha : a = 0
  · have vp : hm hp a = ((1 / 4 : ℝ) : ℂ) := by unfold hm; rw [if_pos ⟨ha, Or.inl rfl⟩]
    have vq : hm hq a = ((1 / 4 : ℝ) : ℂ) := by unfold hm; rw [if_pos ⟨ha, Or.inr rfl⟩]
    have ph : ∀ s : ℤ, ∑ i, ((Pi.single 1 s : Mode) i : ℂ) * (x i : ℂ) = (s : ℂ) * (x 1 : ℂ) := by
      intro s
      rw [Finset.sum_eq_single (1 : Fin 3)]
      · rw [Pi.single_eq_same]
      · intro j _ c; rw [Pi.single_eq_of_ne c]; simp
      · simp
    rw [if_pos ha, vp, vq]
    unfold hp hq
    rw [ph, ph]
    have c := Complex.two_cos (((4 * π * x 1 : ℝ)) : ℂ)
    have e1 : (2 * π * Complex.I * (((2:ℤ) : ℂ) * (x 1 : ℂ))) = (((4 * π * x 1 : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    have e2 : (2 * π * Complex.I * (((-2:ℤ) : ℂ) * (x 1 : ℂ))) = -(((4 * π * x 1 : ℝ)) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, e2, ← mul_add, ← c, ← Complex.ofReal_cos]
    rw [show ((1 / 4 : ℝ) : ℂ) * (2 * ((Real.cos (4 * π * x 1) : ℝ) : ℂ))
        = ((1 / 2 * Real.cos (4 * π * x 1) : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_re _
  · have v : ∀ k, hm k a = 0 := fun k => by unfold hm; rw [if_neg fun c => ha c.1]
    simp [ha, v]

theorem named_solTorus {ν : ℝ} (hν : 0 < ν) :
    Clay.NavierStokes.SolTorus ν (synth (uA (11 / 2 * ν) + OpenObligations.Torus.Scaling.fscale ν hm))
      Clay.NavierStokes.zeroForce := by
  refine target_solTorus hν (le_of_eq (abs_of_pos (by positivity))) (data_scale ν data_hm) ?_
  rw [Yh_scale, abs_of_pos hν, Yh_hm]
  have p := Real.pi_gt_three
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

#print axioms data_summable
#print axioms disturbed_unit
#print axioms disturbed_global
#print axioms target_solTorus
#print axioms wide_solTorus
#print axioms target_field
#print axioms Yh_hm
#print axioms synth_hm
#print axioms named_solTorus
#print axioms outside_radius
#print axioms named_outside

end Jacobs.Geometry.Disturbed
