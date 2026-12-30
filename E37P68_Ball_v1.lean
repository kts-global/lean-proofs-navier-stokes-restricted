import E37P68_Engine_v1
import E37P68_Cross_v1

set_option autoImplicit false
set_option linter.all false

open Set MeasureTheory Filter Topology
open OpenObligations.Torus
open OpenObligations.Torus.Energy hiding tri
open Jacobs.Geometry.Dissipation Jacobs.Geometry.Climb
open Jacobs.Geometry.HighSelf (em rho be dotm)
open Jacobs.Geometry.Pair (C3 pr pairv Tp)
open Jacobs.Geometry.Cyclic Jacobs.Geometry.Disturbed Jacobs.Geometry.Reference Jacobs.Geometry.Sharp
open OpenObligations.Torus.Scaling (fscale)
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Ball

theorem cross_sharp {c : Fin 3 → ℂ} {ρ : ℝ} (ρ0 : 0 ≤ ρ) (B : Box c ρ) {v : Field} (dv : DivFree v)
    (sv : Summable (em v)) (F : Finset Mode) :
    ∑ k ∈ F, em (Jacobs.Geometry.Reference.cross (tri c) v) k / rho k ≤ 1062 / 100 * ρ * ∑' k, em v k := by
  have h := Finset.sum_le_sum (s := F) fun k _ => cross_le (data_tri c).div dv (se_tri c) sv k
  exact h.trans ((pairsum2 (se_tri c) sv F).trans (NN_sharp ρ0 B dv sv))

lemma fscale_tri (e : ℝ) (c : Fin 3 → ℂ) : fscale e (tri c) = tri (fun a => (e : ℂ) * c a) := by
  funext k a
  unfold OpenObligations.Torus.Scaling.fscale tri
  split_ifs
  · rw [mul_div_assoc]
  · have r : star (e : ℂ) = (e : ℂ) := Complex.conj_ofReal e
    rw [star_mul', r, mul_div_assoc]
  · rw [mul_zero]

lemma box_scale {c : Fin 3 → ℂ} {ρ e : ℝ} (B : Box c ρ) (e0 : 0 ≤ e) : Box (fun a => (e : ℂ) * c a) (e * ρ) := by
  have n : ∀ a, ‖(e : ℂ) * c a‖ = e * ‖c a‖ := fun a => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg e0]
  obtain ⟨h0, h1, h2⟩ := B
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> rw [n]
  · have := mul_le_mul_of_nonneg_left h0 e0; linarith
  · have := mul_le_mul_of_nonneg_left h1 e0; linarith
  · have := mul_le_mul_of_nonneg_left h2 e0; linarith

lemma wiener_tri (c : Fin 3 → ℂ) : ∑' k, em (tri c) k ≤ ‖c 0‖ + ‖c 1‖ + ‖c 2‖ := by
  have z : ∀ k ∉ Jacobs.Geometry.Cyclic.six, em (tri c) k = 0 := fun k hk => by
    rw [← norm_vE, tri_out hk]; exact norm_zero
  rw [tsum_eq_sum (s := Jacobs.Geometry.Cyclic.six) z]
  unfold Jacobs.Geometry.Cyclic.six
  rw [Finset.sum_image fun a _ b _ h => mm_inj h]
  simp only [em_tri, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, show (0:Fin 3) + 1 = 1 from rfl,
    show (1:Fin 3) + 1 = 2 from rfl, show (2:Fin 3) + 1 = 0 from rfl]
  linarith

theorem box_unit {ρ0 y0 K0 K1 Rb : ℝ} (c : Fin 3 → ℂ) (ρ00 : 0 ≤ ρ0) (B : Box c ρ0) {h : Field} (H : Data h)
    (K00 : 0 < K0) (m0 : 0 < mK K0 K1) (y00 : 0 ≤ y0) (y0R : y0 < Rb) (cR : 385 / 1000 * Rb < 1)
    (gap : LL K0 K1 y0 + 1 ≤ LL K0 K1 Rb) (k0 : P3 c / Real.sqrt 2 ≤ K0 * (8 * π ^ 2))
    (k1 : (1062 / 100 * ρ0) ^ 2 ≤ 4 * K1 * (8 * π ^ 2)) (hy : Yh h ≤ y0) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T (tri c + h) u := by
  have Da := data_tri c
  have P0 : 0 ≤ P3 c / Real.sqrt 2 := by unfold P3; positivity
  have sh : ∀ k, tri c k ≠ 0 → modeSq k = (1:ℝ) := shell_tri c
  have mu : (0:ℝ) < 8 * π ^ 2 := by positivity
  have e2 : ∀ x : ℝ, Real.exp (-(4 * π ^ 2 * 1 * x)) ^ 2 = Real.exp (-(8 * π ^ 2 * x)) := fun x => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hp : ∀ x : ℝ, 0 ≤ x → ∀ F : Finset Mode, ∑ k ∈ F, em (lerayField (nonlin (heat 1 x (tri c)))) k / rho k
      ≤ P3 c / Real.sqrt 2 * Real.exp (-(8 * π ^ 2 * x)) := by
    intro x _ F
    have e : ∀ k, em (lerayField (nonlin (heat 1 x (tri c)))) k
        = Real.exp (-(8 * π ^ 2 * x)) * em (lerayField (nonlin (tri c))) k := fun k => by
      rw [heat_shell sh, OpenObligations.Torus.Scaling.nonlin_fscale,
        OpenObligations.Torus.Scaling.lerayField_fscale, Jacobs.Geometry.Disturbed.em_scale, e2,
        abs_of_pos (Real.exp_pos _)]
    simp only [e, mul_div_assoc]
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (src_tri c F) (Real.exp_pos _).le
  have X00 : 0 ≤ ‖c 0‖ + ‖c 1‖ + ‖c 2‖ := by positivity
  have hw : ∀ x : ℝ, 0 ≤ x → ∑' k, em (heat 1 x (tri c)) k
      ≤ (‖c 0‖ + ‖c 1‖ + ‖c 2‖) * Real.exp (-(4 * π ^ 2 * x)) := by
    intro x _
    have e : ∀ k, em (heat 1 x (tri c)) k = Real.exp (-(4 * π ^ 2 * x)) * em (tri c) k := fun k => by
      rw [heat_shell sh, Jacobs.Geometry.Disturbed.em_scale, abs_of_pos (Real.exp_pos _), mul_one]
    simp only [e]
    rw [tsum_mul_left, mul_comm]
    exact mul_le_mul_of_nonneg_right (wiener_tri c) (Real.exp_pos _).le
  have C0 := heat_ctl Da (φ := fun x => P3 c / Real.sqrt 2 * Real.exp (-(8 * π ^ 2 * x)))
    (s := fun x => (‖c 0‖ + ‖c 1‖ + ‖c 2‖) * Real.exp (-(4 * π ^ 2 * x))) (by fun_prop) (by fun_prop)
    (fun x _ => mul_nonneg P0 (Real.exp_pos _).le) (fun x _ => mul_nonneg X00 (Real.exp_pos _).le) hp hw
  have two : ‖c 0‖ + ‖c 1‖ + ‖c 2‖ ≤ 2 * (1062 / 100 * ρ0) := by
    obtain ⟨h0, h1, h2⟩ := B
    linarith
  have crs : ∀ x : ℝ, ∀ v : Field, DivFree v → Summable (em v) →
      NN (heat 1 x (tri c)) v ≤ 1062 / 100 * ρ0 * Real.exp (-(4 * π ^ 2 * x)) * ∑' k, em v k := by
    intro x v dv sv
    have e : heat 1 x (tri c) = tri (fun a => (Real.exp (-(4 * π ^ 2 * x)) : ℂ) * c a) := by
      rw [heat_shell sh, fscale_tri]; simp only [mul_one]
    rw [e]
    have h' := NN_sharp (mul_nonneg (Real.exp_pos _).le ρ00) (box_scale B (Real.exp_pos (-(4 * π ^ 2 * x))).le) dv sv
    refine h'.trans (le_of_eq ?_)
    ring
  have C : ∀ T : ℝ, 0 ≤ T → Jacobs.Geometry.SharpEngine.Ctl T (tri c) (fun t => heat 1 t (tri c))
      (fun t => heat 1 t (lerayField (nonlin (tri c))) - heat 1 t (lerayField (nonlin (tri c)))
        + (0 : Field)) (fun x => P3 c / Real.sqrt 2 * Real.exp (-(8 * π ^ 2 * x)))
      (fun x => 1062 / 100 * ρ0 * Real.exp (-(4 * π ^ 2 * x))) := by
    intro T hT
    have z : (fun t : ℝ => heat 1 t (lerayField (nonlin (tri c))) - heat 1 t (lerayField (nonlin (tri c)))
        + (0 : Field)) = fun _ => (0 : Field) := by
      funext t; rw [sub_self, add_zero]
    rw [z]
    have c0 := C0 T hT
    exact
      { init := c0.init
        cls := c0.cls
        major := c0.major
        cont := c0.cont
        deriv := c0.deriv
        phic := c0.phic
        sc := by fun_prop
        phi0 := c0.phi0
        s0 := fun x _ => mul_nonneg (mul_nonneg (by norm_num) ρ00) (Real.exp_pos _).le
        src := c0.src
        wiener := fun x hx => by
          refine (hw x hx.1).trans ?_
          have := mul_le_mul_of_nonneg_right two (Real.exp_pos (-(4 * π ^ 2 * x))).le
          linarith
        crs := fun x _ => crs x }
  refine Jacobs.Geometry.SharpEngine.global_weight Da H C (w := fun x => 8 * π ^ 2 * Real.exp (-(8 * π ^ 2 * x)))
    K00 m0 y00 y0R cR gap (by fun_prop) (fun x => mul_nonneg mu.le (Real.exp_pos _).le) (fun T hT => ?_)
    (fun x _ => ?_) (fun x _ => ?_) hy
  · have d : ∀ x ∈ uIcc (0:ℝ) T, HasDerivAt (fun x => -Real.exp (-(8 * π ^ 2 * x)))
        (8 * π ^ 2 * Real.exp (-(8 * π ^ 2 * x))) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ => -(8 * π ^ 2 * x)) (-(8 * π ^ 2)) x := by
        simpa only [neg_mul, mul_one] using (hasDerivAt_id' x).const_mul (-(8 * π ^ 2))
      exact h1.exp.neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [mul_zero, neg_zero, Real.exp_zero]
    have := Real.exp_pos (-(8 * π ^ 2 * T))
    linarith
  · have h := mul_le_mul_of_nonneg_right k0 (Real.exp_pos (-(8 * π ^ 2 * x))).le
    linarith
  · have h := mul_le_mul_of_nonneg_right k1 (Real.exp_pos (-(8 * π ^ 2 * x))).le
    have e : Real.exp (-(4 * π ^ 2 * x)) ^ 2 = Real.exp (-(8 * π ^ 2 * x)) := by
      have := e2 x; rwa [mul_one] at this
    rw [mul_pow, e]
    linarith

lemma gap47 : LL (815 / 1000) (358 / 1000) (47 / 100) + 1 ≤ LL (815 / 1000) (358 / 1000) (2595 / 1000) := by
  have m : mK (815 / 1000) (358 / 1000) = 44225 / 1000000 := by unfold mK; norm_num

  have u : Real.log (1 + mK (815 / 1000) (358 / 1000) * (47 / 100) / (815 / 1000)) ≤ 251880 / 10000000 := by
    rw [m, Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have l : (131740:ℝ) / 1000000 ≤ Real.log (1 + mK (815 / 1000) (358 / 1000) * (2595 / 1000) / (815 / 1000)) := by
    rw [m, Real.le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (x := 131740 / 1000000) (by norm_num) (by norm_num) (n := 5) (by norm_num)).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  unfold LL
  rw [m] at u l ⊢
  have a : (0:ℝ) ≤ (1 + 385 / 1000 * (815 / 1000) / (44225 / 1000000)) / (44225 / 1000000) := by norm_num
  have h1 := mul_le_mul_of_nonneg_left u a
  have h2 := mul_le_mul_of_nonneg_left l a
  refine le_trans (add_le_add (add_le_add le_rfl h1) le_rfl) (le_trans ?_ (add_le_add le_rfl h2))
  norm_num

lemma constants47 {c : Fin 3 → ℂ} (B : Box c 1) : P3 c / Real.sqrt 2 ≤ 815 / 1000 * (8 * π ^ 2)
    ∧ (1062 / 100 * (1:ℝ)) ^ 2 ≤ 4 * (358 / 1000) * (8 * π ^ 2) := by
  obtain ⟨h0, h1, h2⟩ := B
  have p := Real.pi_gt_d6
  have p2 : (3.141592:ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) p.le 2
  have s : (14142135:ℝ) / 10000000 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have P : P3 c ≤ 91 := by
    unfold P3
    have a := mul_le_mul h0 h1 (norm_nonneg (c 1)) (by norm_num : (0:ℝ) ≤ 7 * 1)
    have b := mul_le_mul h1 h2 (norm_nonneg (c 2)) (by norm_num : (0:ℝ) ≤ 7 * 1)
    have d := mul_le_mul h2 h0 (norm_nonneg (c 0)) (by norm_num : (0:ℝ) ≤ 3 * 1)
    linarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have m := mul_le_mul p2 s (by norm_num) (by positivity)
    have c' : (91:ℝ) ≤ 815 / 1000 * (8 * π ^ 2) * Real.sqrt 2 := by norm_num at m ⊢; nlinarith
    linarith
  · norm_num at p2 ⊢; nlinarith

theorem box_global {ν : ℝ} (hν : 0 < ν) {c : Fin 3 → ℂ} (B : Box c ν) {h : Field} (H : Data h)
    (hy : Yh h ≤ 47 * ν / 100) : ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T (tri c + h) u := by
  refine lift_viscosity hν ?_
  have νi : 0 < ν⁻¹ := inv_pos.2 hν
  have split : fscale ν⁻¹ (tri c + h) = tri (fun a => ((ν⁻¹ : ℝ) : ℂ) * c a) + fscale ν⁻¹ h := by
    rw [← fscale_tri]
    funext k i
    unfold OpenObligations.Torus.Scaling.fscale
    simp only [Pi.add_apply, mul_add]
  rw [split]
  have B' : Box (fun a => ((ν⁻¹ : ℝ) : ℂ) * c a) 1 := by
    have := box_scale B νi.le
    rwa [inv_mul_cancel₀ hν.ne'] at this
  have hy' : Yh (fscale ν⁻¹ h) ≤ 47 / 100 := by
    rw [Yh_scale, abs_of_pos νi, inv_mul_le_iff₀ hν]; linarith
  exact box_unit (ρ0 := 1) (y0 := 47 / 100) (K0 := 815 / 1000) (K1 := 358 / 1000) (Rb := 2595 / 1000) _
    zero_le_one B' (data_scale ν⁻¹ H) (by norm_num) (by unfold mK; norm_num) (by norm_num) (by norm_num)
    (by norm_num) gap47 (constants47 B').1 (constants47 B').2 hy'

theorem box_solTorus {ν : ℝ} (hν : 0 < ν) {c : Fin 3 → ℂ} (B : Box c ν) {h : Field} (H : Data h)
    (hy : Yh h ≤ 47 * ν / 100) :
    Clay.NavierStokes.SolTorus ν (synth (tri c + h)) Clay.NavierStokes.zeroForce :=
  Jacobs.Geometry.Middle.solTorus_synth_of_global hν (data_sum (data_tri c) H) (box_global hν B H hy)

lemma box_cN {ν : ℝ} (hν : 0 < ν) : Box (cN ν) ν := by
  obtain ⟨n0, n1, n2⟩ := nc hν
  exact ⟨n0.le, n1.le, n2.le⟩

theorem named_solTorus47 {ν : ℝ} (hν : 0 < ν) {h : Field} (H : Data h) (hy : Yh h ≤ 47 * ν / 100) :
    Clay.NavierStokes.SolTorus ν (synth (tri (cN ν) + h)) Clay.NavierStokes.zeroForce :=
  box_solTorus hν (box_cN hν) H hy

end Jacobs.Geometry.Ball

#print axioms Jacobs.Geometry.Ball.cross_sharp
#print axioms Jacobs.Geometry.Ball.box_solTorus
#print axioms Jacobs.Geometry.Ball.named_solTorus47
#check @Jacobs.Geometry.Ball.named_solTorus47
#print Jacobs.Geometry.Disturbed.Yh
