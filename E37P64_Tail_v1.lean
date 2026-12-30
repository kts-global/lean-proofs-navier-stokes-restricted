import E37P64_Records_v2
import E37P62_Price_v1

set_option autoImplicit false
set_option linter.all false

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon
open Jacobs.Geometry.HighSelf
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Climb

def chi (Λ : ℝ) (f : Field) : ℝ := ∑' k, HighSelf.em (highF Λ f) k / rho k
def yy (Λ : ℝ) (f : Field) : ℝ := ∑' k, HighSelf.em (highF Λ f) k
def x1 (Λ : ℝ) (f : Field) : ℝ := ∑' k, be (highF Λ f) k
def lo (Λ : ℝ) (f : Field) : ℝ := ∑ k ∈ lowSet Λ, HighSelf.em f k
def x0 (f : Field) : ℝ := ∑' k, HighSelf.em f k
def xt (f : Field) : ℝ := ∑' k, be f k
def cv (f : Field) (k : Mode) : ℝ := ∑' j, HighSelf.em f j * HighSelf.em f (k - j)

variable {f : Field} {Λ : ℝ} {S : Mode → ℝ}

lemma em_high (Λ : ℝ) (f : Field) (k : Mode) :
    HighSelf.em (highF Λ f) k = if waveSq k ≤ Λ ^ 2 then 0 else HighSelf.em f k := by
  unfold HighSelf.em; rw [modeE_high]; split_ifs <;> simp

lemma wave_zero : waveSq (0 : Mode) = 0 := by simp [waveSq, modeSq]

lemma high_ne {k : Mode} (h : ¬ waveSq k ≤ Λ ^ 2) : k ≠ 0 := by
  rintro rfl; exact h (by rw [wave_zero]; positivity)

lemma rho_ge {k : Mode} (hk : k ≠ 0) : 1 ≤ rho k := by
  rw [rho_eq]
  have a : 1 ≤ Real.sqrt (modeSq k) := Real.one_le_sqrt.2 (modeSq_one hk)
  nlinarith [Real.pi_gt_three]

lemma em_high_le (k : Mode) : HighSelf.em (highF Λ f) k ≤ HighSelf.em f k := by
  rw [em_high]; split_ifs
  · exact HighSelf.em_nn f k
  · exact le_rfl

lemma be_high_le (k : Mode) : be (highF Λ f) k ≤ be f k :=
  mul_le_mul_of_nonneg_left (em_high_le k) (rho_nn k)

lemma em_le_be (m : f 0 = 0) (k : Mode) : HighSelf.em f k ≤ be f k := by
  by_cases hk : k = 0
  · rw [hk, em_zero_of m]; exact be_nn f 0
  · unfold be; nlinarith [rho_ge hk, HighSelf.em_nn f k]

lemma chi_term_nn (k : Mode) : 0 ≤ HighSelf.em (highF Λ f) k / rho k :=
  div_nonneg (HighSelf.em_nn _ _) (rho_nn _)

lemma chi_term_le (k : Mode) : HighSelf.em (highF Λ f) k / rho k ≤ HighSelf.em f k := by
  rw [em_high]; split_ifs with h
  · rw [zero_div]; exact HighSelf.em_nn f k
  · exact div_le_self (HighSelf.em_nn f k) (rho_ge (high_ne h))

section dominated

variable (sS : Summable S) (hS : ∀ k, be f k ≤ S k) (m : f 0 = 0)
include sS hS m

lemma s_em : Summable (HighSelf.em f) :=
  Summable.of_nonneg_of_le (HighSelf.em_nn f) (fun k => (em_le_be m k).trans (hS k)) sS

omit m in
lemma s_be : Summable (be f) := Summable.of_nonneg_of_le (be_nn f) hS sS

lemma s_yy : Summable (HighSelf.em (highF Λ f)) :=
  Summable.of_nonneg_of_le (HighSelf.em_nn _) em_high_le (s_em sS hS m)

omit m in
lemma s_x1 : Summable (be (highF Λ f)) := Summable.of_nonneg_of_le (be_nn _) be_high_le (s_be sS hS)

lemma s_chi : Summable (fun k => HighSelf.em (highF Λ f) k / rho k) :=
  Summable.of_nonneg_of_le chi_term_nn chi_term_le (s_em sS hS m)

lemma x0_split : x0 f = lo Λ f + yy Λ f := by
  have e : ∀ k, HighSelf.em f k
      = (if k ∈ lowSet Λ then HighSelf.em f k else 0) + HighSelf.em (highF Λ f) k := by
    intro k
    rw [em_high]
    by_cases h : waveSq k ≤ Λ ^ 2
    · rw [if_pos (mem_lowSet.2 h), if_pos h, add_zero]
    · rw [if_neg (fun c => h (mem_lowSet.1 c)), if_neg h, zero_add]
  have fin : HasSum (fun k => if k ∈ lowSet Λ then HighSelf.em f k else 0) (lo Λ f) := by
    have this : HasSum (fun k => if k ∈ lowSet Λ then HighSelf.em f k else 0)
        (∑ k ∈ lowSet Λ, if k ∈ lowSet Λ then HighSelf.em f k else 0) :=
      hasSum_sum_of_ne_finset_zero (fun k hk => if_neg hk)
    rwa [Finset.sum_congr rfl (fun k hk => if_pos hk)] at this
  unfold x0
  rw [tsum_congr e]
  exact (fin.add (s_yy sS hS m).hasSum).tsum_eq

omit m in
lemma xt_split (hΛ : 0 ≤ Λ) : xt f ≤ Λ * lo Λ f + x1 Λ f := by
  have e : ∀ k, be f k ≤ (if k ∈ lowSet Λ then Λ * HighSelf.em f k else 0) + be (highF Λ f) k := by
    intro k
    unfold be
    rw [em_high]
    by_cases h : waveSq k ≤ Λ ^ 2
    · rw [if_pos (mem_lowSet.2 h), if_pos h, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (HighSelf.rho_le_of_low hΛ (mem_lowSet.2 h)) (HighSelf.em_nn f k)
    · rw [if_neg (fun c => h (mem_lowSet.1 c)), if_neg h, zero_add]
  have fin : HasSum (fun k => if k ∈ lowSet Λ then Λ * HighSelf.em f k else 0) (Λ * lo Λ f) := by
    have this : HasSum (fun k => if k ∈ lowSet Λ then Λ * HighSelf.em f k else 0)
        (∑ k ∈ lowSet Λ, if k ∈ lowSet Λ then Λ * HighSelf.em f k else 0) :=
      hasSum_sum_of_ne_finset_zero (fun k hk => if_neg hk)
    rw [Finset.sum_congr rfl (fun k hk => if_pos hk), ← Finset.mul_sum] at this
    exact this
  have t := fin.add (s_x1 (Λ := Λ) sS hS).hasSum
  exact hasSum_le e (s_be sS hS).hasSum t

lemma yy_sq : yy Λ f ^ 2 ≤ chi Λ f * x1 Λ f := by
  have q : ∀ s : ℝ, 0 ≤ chi Λ f * (s * s) + (-(2 * yy Λ f)) * s + x1 Λ f := by
    intro s
    have e : chi Λ f * (s * s) + (-(2 * yy Λ f)) * s + x1 Λ f
        = ∑' k, (HighSelf.em (highF Λ f) k / rho k * (s * s) + HighSelf.em (highF Λ f) k * (-(2 * s))
          + be (highF Λ f) k) := by
      have a := (((s_chi (Λ := Λ) sS hS m).mul_right (s * s)).add
        ((s_yy (Λ := Λ) sS hS m).mul_right (-(2 * s))))
      rw [a.tsum_add (s_x1 (Λ := Λ) sS hS), ((s_chi (Λ := Λ) sS hS m).mul_right (s * s)).tsum_add
        ((s_yy (Λ := Λ) sS hS m).mul_right (-(2 * s))), tsum_mul_right, tsum_mul_right]
      unfold chi yy x1; ring
    rw [e]
    refine tsum_nonneg fun k => ?_
    unfold be
    rw [em_high]
    split_ifs with h
    · simp
    · have r := lt_of_lt_of_le one_pos (rho_ge (high_ne h))
      have w : HighSelf.em f k / rho k * (s * s) + HighSelf.em f k * (-(2 * s)) + rho k * HighSelf.em f k
          = HighSelf.em f k / rho k * (s - rho k) ^ 2 := by
        field_simp; ring
      rw [w]
      exact mul_nonneg (div_nonneg (HighSelf.em_nn f k) r.le) (sq_nonneg _)
  have d := discrim_le_zero q
  unfold discrim at d
  nlinarith

lemma cv_sum (h : InHs 2 f) (F : Finset Mode) : ∑ k ∈ F, cv f k ≤ x0 f ^ 2 := by
  have s := s_em sS hS m
  have sP := s.mul_of_nonneg s (HighSelf.em_nn f) (HighSelf.em_nn f)
  have tP := s.tsum_mul_tsum s sP
  let e : Mode × Mode ≃ Mode × Mode :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun q => (q.1 + q.2, q.1)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have sQ : Summable fun p : Mode × Mode => HighSelf.em f p.2 * HighSelf.em f (p.1 - p.2) :=
    (e.summable_iff (f := fun q : Mode × Mode => HighSelf.em f q.1 * HighSelf.em f q.2)).2 sP
  have tQ : ∑' p : Mode × Mode, HighSelf.em f p.2 * HighSelf.em f (p.1 - p.2) = x0 f ^ 2 := by
    have := e.tsum_eq (fun q : Mode × Mode => HighSelf.em f q.1 * HighSelf.em f q.2)
    refine this.trans (tP.symm.trans ?_)
    unfold x0; ring
  rw [← tQ, sQ.tsum_prod]
  exact sQ.prod.sum_le_tsum F fun k _ => tsum_nonneg fun j => mul_nonneg (HighSelf.em_nn _ _) (HighSelf.em_nn _ _)

lemma stretch_le (h : InHs 2 f) : |stretching f| ≤ xt f * gradSq f := by
  have sb := s_be sS hS
  obtain ⟨W, hW⟩ : ∃ W : Mode → ℝ, W = modeE (vort f) := ⟨_, rfl⟩
  have Wnn : ∀ k, 0 ≤ W k := fun k => by rw [hW]; exact modeE_nn _ k
  have p0 : (0:ℝ) < 4 * π ^ 2 := by positivity
  have Wle : ∀ k, 4 * π ^ 2 * W k ≤ waveSq k * modeE f k := by
    intro k
    rw [hW]
    have l : modeE (vort f) k ≤ modeSq k * modeE f k := by
      unfold modeE modeSq vort
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, norm_mul, Complex.norm_I, one_mul,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        sub_zero, zero_sub, add_zero, zero_add]
      nlinarith [sq_nonneg (((k 0 : ℤ) : ℝ) * (f k 0).re + ((k 1 : ℤ) : ℝ) * (f k 1).re + ((k 2 : ℤ) : ℝ) * (f k 2).re),
        sq_nonneg (((k 0 : ℤ) : ℝ) * (f k 0).im + ((k 1 : ℤ) : ℝ) * (f k 1).im + ((k 2 : ℤ) : ℝ) * (f k 2).im)]
    have := mul_le_mul_of_nonneg_left l p0.le
    unfold waveSq; linarith
  have sW : Summable W := by
    refine Summable.of_nonneg_of_le Wnn (fun k => ?_) ((summable_grad h).div_const (4 * π ^ 2))
    rw [le_div_iff₀ p0]; linarith [Wle k]
  have tW : 4 * π ^ 2 * ∑' k, W k ≤ gradSq f := by
    rw [← tsum_mul_left]; exact (sW.mul_left _).tsum_le_tsum Wle (summable_grad h)
  have sP := sb.mul_of_nonneg sW (be_nn f) Wnn
  have tP := sb.tsum_mul_tsum sW sP
  let e : Mode × Mode ≃ Mode × Mode :=
    { toFun := fun p => (p.1 - p.2, p.1)
      invFun := fun q => (q.2, q.2 - q.1)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  have s1 : Summable fun p : Mode × Mode => be f (p.1 - p.2) * W p.2 :=
    (shiftPair.symm.summable_iff (f := fun q : Mode × Mode => be f q.1 * W q.2)).2 sP
  have t1 : ∑' p : Mode × Mode, be f (p.1 - p.2) * W p.2 = xt f * ∑' k, W k :=
    (shiftPair.symm.tsum_eq (fun q : Mode × Mode => be f q.1 * W q.2)).trans tP.symm
  have s2 : Summable fun p : Mode × Mode => be f (p.1 - p.2) * W p.1 :=
    (e.summable_iff (f := fun q : Mode × Mode => be f q.1 * W q.2)).2 sP
  have t2 : ∑' p : Mode × Mode, be f (p.1 - p.2) * W p.1 = xt f * ∑' k, W k :=
    (e.tsum_eq (fun q : Mode × Mode => be f q.1 * W q.2)).trans tP.symm
  have hb := (s1.hasSum.add s2.hasSum).div_const (4 * π)
  rw [t1, t2] at hb
  have bd : ∀ p : Mode × Mode, ‖tri3 (vort f) f (vort f) p‖
      ≤ (be f (p.1 - p.2) * W p.2 + be f (p.1 - p.2) * W p.1) / (4 * π) := by
    rintro ⟨k, j⟩
    have t := HighSelf.tri3_le (vort f) f (vort f) k j
    rw [le_div_iff₀ (by positivity)]
    have a := HighSelf.em_sq (vort f) j
    have b := HighSelf.em_sq (vort f) k
    show _ ≤ be f (k - j) * W j + be f (k - j) * W k
    rw [hW, ← a, ← b]
    have c : be f (k - j) = 2 * π * Real.sqrt (modeSq (k - j)) * HighSelf.em f (k - j) := by
      unfold be; rw [rho_eq]
    have t' := mul_le_mul_of_nonneg_right t (by positivity : (0:ℝ) ≤ 4 * π)
    refine t'.trans ?_
    have key := mul_nonneg (be_nn f (k - j)) (sq_nonneg (HighSelf.em (vort f) j - HighSelf.em (vort f) k))
    rw [c] at key ⊢
    nlinarith [key]
  have n := tsum_of_norm_bounded hb bd
  unfold stretching
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, HighSelf.norm_two_pi_I, norm_mul, Complex.norm_real, Real.norm_of_nonneg p0.le]
  have X0 : 0 ≤ xt f := tsum_nonneg (be_nn f)
  have r := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n p0.le) (by positivity : (0:ℝ) ≤ 2 * π)
  refine r.trans ?_
  have z : 2 * π * (4 * π ^ 2 * ((xt f * ∑' k, W k + xt f * ∑' k, W k) / (4 * π)))
      = xt f * (4 * π ^ 2 * ∑' k, W k) := by
    have := Real.pi_ne_zero
    field_simp; ring
  rw [z]
  exact mul_le_mul_of_nonneg_left tW X0

end dominated

lemma cv_nn (k : Mode) : 0 ≤ cv f k := tsum_nonneg fun j => mul_nonneg (HighSelf.em_nn _ _) (HighSelf.em_nn _ _)

lemma transfer_cv (h : InHs 2 f) (hd : DivFree f) (k : Mode) : |transfer f k| ≤ be f k * cv f k := by
  obtain ⟨se, _⟩ := Records.sq_em h
  obtain ⟨sc, _⟩ := Records.conv_le (HighSelf.em_nn f) (HighSelf.em_nn f) se se k
  refine Records.transfer_le h k (B := fun j => be f k * (HighSelf.em f j * HighSelf.em f (k - j)))
    (sc.mul_left _) (le_of_eq tsum_mul_left) fun j => ?_
  have this := mul_le_mul_of_nonneg_right (Records.tri3_far hd f f k j) (by positivity : (0:ℝ) ≤ 2 * π)
  refine this.trans (le_of_eq ?_)
  unfold be; rw [rho_eq]; ring

lemma lo_sq (h : InHs 2 f) (m : f 0 = 0) (hΛ : 0 ≤ Λ) : lo Λ f ^ 2 ≤ Λ ^ 3 / 9 * total f := by
  have a := Records.low_moment h hΛ 0
  have e : lo Λ f = ∑ k ∈ (lowSet Λ).erase 0, rho k ^ 0 * HighSelf.em f k := by
    unfold lo
    rw [← Finset.sum_erase (lowSet Λ) (f := HighSelf.em f) (a := 0) (em_zero_of m)]
    exact Finset.sum_congr rfl fun k _ => by rw [pow_zero, one_mul]
  have l0 : 0 ≤ lo Λ f := Finset.sum_nonneg fun k _ => HighSelf.em_nn f k
  rw [← e] at a
  have b := pow_le_pow_left₀ l0 a 2
  have c : (0:ℝ) ≤ Λ ^ 3 / 9 * Λ ^ (2 * 0) := by positivity
  rw [mul_pow, Real.sq_sqrt c, Real.sq_sqrt (HighSelf.total_nn f)] at b
  simpa using b

lemma chi_nn : 0 ≤ chi Λ f := tsum_nonneg chi_term_nn
lemma x1_nn : 0 ≤ x1 Λ f := tsum_nonneg (be_nn _)
lemma lo_nn : 0 ≤ lo Λ f := Finset.sum_nonneg fun k _ => HighSelf.em_nn f k

theorem chi_four (h : InHs 2 f) :
    4 * π ^ 2 * chi Λ f ^ 4 ≤ total (highF Λ f) * gradSq (highF Λ f) := by
  obtain ⟨v, hv⟩ : ∃ v : Field, v = fun k a => (((rho k)⁻¹ : ℝ) : ℂ) * highF Λ f k a := ⟨_, rfl⟩
  have hz : ∀ k, waveSq k ≤ Λ ^ 2 → highF Λ f k = 0 := fun k c => by unfold highF; rw [if_pos c]
  have hw := inHs_high h Λ
  have v2 : InHs 2 v := by
    refine inHs_of_le hw fun k a => ?_
    rw [hv]
    show ‖(((rho k)⁻¹ : ℝ) : ℂ) * highF Λ f k a‖ ≤ _
    by_cases c : waveSq k ≤ Λ ^ 2
    · rw [hz k c]; simp
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (rho_nn k))]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (rho_ge (high_ne c)))
  have v0 : v 0 = 0 := by
    rw [hv]; funext a
    show (((rho 0)⁻¹ : ℝ) : ℂ) * highF Λ f 0 a = 0
    rw [hz 0 (by rw [wave_zero]; positivity)]; simp
  have mv : ∀ k, modeE v k = ((rho k)⁻¹) ^ 2 * modeE (highF Λ f) k := by
    intro k
    rw [hv]; unfold modeE
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (rho_nn k)), mul_pow]
  have av : ∀ k, amp v k = HighSelf.em (highF Λ f) k / rho k := by
    intro k
    have a : amp v k ^ 2 = (HighSelf.em (highF Λ f) k / rho k) ^ 2 := by
      rw [amp_sq, mv, div_pow, HighSelf.em_sq, inv_pow]; ring
    exact (pow_left_inj₀ (amp_nn v k) (chi_term_nn k) two_ne_zero).1 a
  have can : ∀ k, waveSq k * modeE v k = modeE (highF Λ f) k := by
    intro k
    rw [mv]
    by_cases c : waveSq k ≤ Λ ^ 2
    · rw [modeE_high, if_pos c]; simp
    · have r := lt_of_lt_of_le one_pos (rho_ge (high_ne c))
      rw [← rho_sq]; field_simp
  have g1 : gradSq v = total (highF Λ f) := tsum_congr can
  have g2 : lapSq v = gradSq (highF Λ f) := tsum_congr fun k => by
    rw [pow_two, mul_assoc, can]
  have b := (l1_sq_le v2 v0).2
  rw [tsum_congr av, g1, g2, le_div_iff₀ (by positivity)] at b
  have P : 0 ≤ total (highF Λ f) * gradSq (highF Λ f) := mul_nonneg (HighSelf.total_nn _) (gradSq_nn _)
  have c := pow_le_pow_left₀ (by positivity) b 2
  rw [Real.sq_sqrt P] at c
  have e : (∑' k, HighSelf.em (highF Λ f) k / rho k) = chi Λ f := rfl
  rw [e] at c
  nlinarith [c]

#print axioms yy_sq
#print axioms cv_sum
#print axioms stretch_le
#print axioms transfer_cv
#print axioms lo_sq
#print axioms chi_four

end Jacobs.Geometry.Climb
