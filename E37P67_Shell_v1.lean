import E37P67_Engine_v1
import E37P65_Eigen_v1

set_option autoImplicit false
set_option linter.all false

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation Jacobs.Geometry.Climb
open Jacobs.Geometry.HighSelf (em rho be dotm)
open Jacobs.Geometry.Pair (C3 pr pairv Tp)
open Jacobs.Geometry.Cyclic Jacobs.Geometry.Disturbed
open OpenObligations.Torus.Scaling (fscale)
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Reference

local notation "⟪" x ", " y "⟫" => inner ℂ x y

lemma heat_apply (t : ℝ) (a : Field) (k : Mode) (i : Fin 3) : heat 1 t a k i = (heatMult 1 t k : ℂ) * a k i := rfl

lemma hm_pos (t : ℝ) (k : Mode) : 0 < heatMult 1 t k := by unfold heatMult; exact Real.exp_pos _

lemma hm_le {t : ℝ} (ht : 0 ≤ t) (k : Mode) : heatMult 1 t k ≤ 1 := by
  unfold heatMult
  refine Real.exp_le_one_iff.2 ?_
  have w := OpenObligations.Torus.Energy.waveSq_nn k
  have := mul_nonneg w ht
  linarith

lemma hm_neg (t : ℝ) (k : Mode) : heatMult 1 t (-k) = heatMult 1 t k := by
  have m : modeSq (-k) = modeSq k := by unfold modeSq; simp
  unfold heatMult waveSq; rw [m]

lemma em_heat (t : ℝ) (a : Field) (k : Mode) : em (heat 1 t a) k = heatMult 1 t k * em a k := by
  rw [← norm_vE, ← norm_vE]
  have e : vE (heat 1 t a k) = (heatMult 1 t k : ℂ) • vE (a k) := PiLp.ext fun i => rfl
  rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hm_pos t k).le]

lemma data_heat {a : Field} (Da : Data a) {t : ℝ} (ht : 0 ≤ t) : Data (heat 1 t a) where
  smooth r i := by
    refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun k => ?_) (Da.smooth r i)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
    show ‖heat 1 t a k i‖ ≤ ‖a k i‖
    rw [heat_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm_pos t k).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hm_le ht k)
  div k := by
    have e : ∑ i, (k i : ℂ) * heat 1 t a k i = (heatMult 1 t k : ℂ) * ∑ i, (k i : ℂ) * a k i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [heat_apply]; ring
    rw [e, Da.div k, mul_zero]
  real k i := by
    rw [heat_apply, heat_apply, hm_neg, Da.real k i, star_mul', Complex.star_def, Complex.conj_ofReal]
  mean := by
    funext i
    rw [heat_apply, Da.mean]
    simp

lemma heat_ctl {a : Field} (Da : Data a) {φ s : ℝ → ℝ} (pc : Continuous φ) (sc : Continuous s)
    (p0 : ∀ x, 0 ≤ x → 0 ≤ φ x) (s0 : ∀ x, 0 ≤ x → 0 ≤ s x)
    (hp : ∀ x, 0 ≤ x → ∀ F : Finset Mode, ∑ k ∈ F, em (lerayField (nonlin (heat 1 x a))) k / rho k ≤ φ x)
    (hs : ∀ x, 0 ≤ x → ∑' k, em (heat 1 x a) k ≤ s x) (T : ℝ) (hT : 0 ≤ T) :
    Ctl T a (fun x => heat 1 x a) (fun _ => 0) φ s where
  init := by
    funext k i
    rw [heat_apply]
    have : heatMult 1 0 k = 1 := by unfold heatMult; simp
    rw [this]; simp
  cls x hx := by
    have D := data_heat Da hx.1
    exact ⟨D.div, D.real, D.mean⟩
  major := by
    refine ⟨be a, (data_summable Da).1, fun x hx k => ?_⟩
    unfold Jacobs.Geometry.HighSelf.be
    rw [em_heat]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Jacobs.Geometry.HighSelf.em_nn _ _) (hm_le hx.1 k))
      (Jacobs.Geometry.HighSelf.rho_nn k)
  cont k i := by
    have h : Continuous fun x => ((heatMult 1 x k : ℝ) : ℂ) * a k i := by
      refine (Complex.continuous_ofReal.comp ?_).mul continuous_const
      unfold heatMult; fun_prop
    exact h.continuousOn
  deriv x hx k i := by
    have h1 : HasDerivAt (fun y : ℝ => -(1 * waveSq k * y)) (-(1 * waveSq k)) x := by
      simpa only [neg_mul, mul_one] using (hasDerivAt_id' x).const_mul (-(1 * waveSq k))
    have h2 := h1.exp.ofReal_comp.mul_const (a k i)
    have e : (fun y => heat 1 y a k i) = fun y => ((Real.exp (-(1 * waveSq k * y)) : ℝ) : ℂ) * a k i := by
      funext y; rfl
    rw [e]
    refine h2.congr_deriv ?_
    rw [heat_apply]
    unfold heatMult
    simp only [Pi.zero_apply, sub_zero]
    push_cast; ring
  phic := pc.continuousOn
  sc := sc.continuousOn
  phi0 x hx := p0 x hx.1
  s0 x hx := s0 x hx.1
  src x hx F := by
    simp only [sub_zero]
    exact hp x hx.1 F
  wiener x hx := hs x hx.1

theorem heat_gron {a h : Field} (Da : Data a) (H : Data h) {φ s : ℝ → ℝ} (pc : Continuous φ) (sc : Continuous s)
    (p0 : ∀ x, 0 ≤ x → 0 ≤ φ x) (s0 : ∀ x, 0 ≤ x → 0 ≤ s x)
    (hp : ∀ x, 0 ≤ x → ∀ F : Finset Mode, ∑ k ∈ F, em (lerayField (nonlin (heat 1 x a))) k / rho k ≤ φ x)
    (hs : ∀ x, 0 ≤ x → ∑' k, em (heat 1 x a) k ≤ s x) {y0 q Ip Is : ℝ} (q0 : 0 ≤ q) (cq : 385 / 1000 * q < 1)
    (hIp : ∀ T : ℝ, 0 ≤ T → ∫ x in (0:ℝ)..T, φ x ≤ Ip) (hIs : ∀ T : ℝ, 0 ≤ T → ∫ x in (0:ℝ)..T, s x ^ 2 ≤ Is)
    (small : (y0 + Ip) * Real.exp (Is / (4 * (1 - 385 / 1000 * q))) < q) (hy : Yh h ≤ y0) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T (a + h) u :=
  global_gron Da H (heat_ctl Da pc sc p0 s0 hp hs) q0 cq hIp hIs small hy

lemma heat_shell {a : Field} {lam : ℝ} (sh : ∀ k, a k ≠ 0 → modeSq k = lam) (t : ℝ) :
    heat 1 t a = fscale (Real.exp (-(4 * π ^ 2 * lam * t))) a := by
  funext k i
  rw [heat_apply]
  unfold OpenObligations.Torus.Scaling.fscale
  by_cases h : a k = 0
  · rw [h]; simp
  unfold heatMult waveSq
  rw [sh k h]
  congr 2
  congr 1
  ring

theorem shell_unit {a h : Field} (Da : Data a) (H : Data h) {lam Φ0 X0 y0 K0 K1 Rb : ℝ} (lp : 0 < lam)
    (sh : ∀ k, a k ≠ 0 → modeSq k = lam)
    (hΦ : ∀ F : Finset Mode, ∑ k ∈ F, em (lerayField (nonlin a)) k / rho k ≤ Φ0) (hX : ∑' k, em a k ≤ X0)
    (K00 : 0 < K0) (m0 : 0 < mK K0 K1) (y00 : 0 ≤ y0) (y0R : y0 < Rb) (cR : 385 / 1000 * Rb < 1)
    (gap : LL K0 K1 y0 + 1 ≤ LL K0 K1 Rb) (k0 : Φ0 ≤ K0 * (8 * π ^ 2 * lam))
    (k1 : X0 ^ 2 ≤ 4 * K1 * (8 * π ^ 2 * lam)) (hy : Yh h ≤ y0) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T (a + h) u := by
  have P0 : 0 ≤ Φ0 := by simpa using hΦ ∅
  have X00 : 0 ≤ X0 := (tsum_nonneg fun k => Jacobs.Geometry.HighSelf.em_nn a k).trans hX
  have mu : 0 < 8 * π ^ 2 * lam := by positivity
  have e2 : ∀ x : ℝ, Real.exp (-(4 * π ^ 2 * lam * x)) ^ 2 = Real.exp (-(8 * π ^ 2 * lam * x)) := fun x => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hp : ∀ x : ℝ, 0 ≤ x → ∀ F : Finset Mode, ∑ k ∈ F, em (lerayField (nonlin (heat 1 x a))) k / rho k
      ≤ Φ0 * Real.exp (-(8 * π ^ 2 * lam * x)) := by
    intro x _ F
    have e : ∀ k, em (lerayField (nonlin (heat 1 x a))) k
        = Real.exp (-(8 * π ^ 2 * lam * x)) * em (lerayField (nonlin a)) k := fun k => by
      rw [heat_shell sh, OpenObligations.Torus.Scaling.nonlin_fscale,
        OpenObligations.Torus.Scaling.lerayField_fscale, em_scale, e2, abs_of_pos (Real.exp_pos _)]
    simp only [e, mul_div_assoc]
    rw [← Finset.mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hΦ F) (Real.exp_pos _).le
  have hs : ∀ x : ℝ, 0 ≤ x → ∑' k, em (heat 1 x a) k ≤ X0 * Real.exp (-(4 * π ^ 2 * lam * x)) := by
    intro x _
    have e : ∀ k, em (heat 1 x a) k = Real.exp (-(4 * π ^ 2 * lam * x)) * em a k := fun k => by
      rw [heat_shell sh, em_scale, abs_of_pos (Real.exp_pos _)]
    simp only [e]
    rw [tsum_mul_left, mul_comm]
    exact mul_le_mul_of_nonneg_right hX (Real.exp_pos _).le
  have C := heat_ctl Da (φ := fun x => Φ0 * Real.exp (-(8 * π ^ 2 * lam * x)))
    (s := fun x => X0 * Real.exp (-(4 * π ^ 2 * lam * x))) (by fun_prop) (by fun_prop)
    (fun x _ => mul_nonneg P0 (Real.exp_pos _).le) (fun x _ => mul_nonneg X00 (Real.exp_pos _).le) hp hs
  refine global_weight Da H C (w := fun x => 8 * π ^ 2 * lam * Real.exp (-(8 * π ^ 2 * lam * x)))
    K00 m0 y00 y0R cR gap (by fun_prop) (fun x => mul_nonneg mu.le (Real.exp_pos _).le) (fun T hT => ?_)
    (fun x _ => ?_) (fun x _ => ?_) hy
  · have d : ∀ x ∈ uIcc (0:ℝ) T, HasDerivAt (fun x => -Real.exp (-(8 * π ^ 2 * lam * x)))
        (8 * π ^ 2 * lam * Real.exp (-(8 * π ^ 2 * lam * x))) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ => -(8 * π ^ 2 * lam * x)) (-(8 * π ^ 2 * lam)) x := by
        simpa only [neg_mul, mul_one] using (hasDerivAt_id' x).const_mul (-(8 * π ^ 2 * lam))
      exact h1.exp.neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [mul_zero, neg_zero, Real.exp_zero]
    have := Real.exp_pos (-(8 * π ^ 2 * lam * T))
    linarith
  · have h := mul_le_mul_of_nonneg_right k0 (Real.exp_pos (-(8 * π ^ 2 * lam * x))).le
    linarith
  · have h := mul_le_mul_of_nonneg_right k1 (Real.exp_pos (-(8 * π ^ 2 * lam * x))).le
    rw [mul_pow, e2]
    linarith

lemma lift_viscosity {ν : ℝ} (hν : 0 < ν) {f : Field}
    (g : ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T (fscale ν⁻¹ f) u) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T f u := by
  obtain ⟨w, hw⟩ := g
  refine ⟨fun t => fscale ν (w (ν * t)), fun T hT => ?_⟩
  have s := OpenObligations.Torus.Scaling.mild_scale_up 2 ν T hν hT (fscale ν⁻¹ f) w (hw (ν * T) (mul_nonneg hν.le hT))
  have e : fscale ν (fscale ν⁻¹ f) = f := by
    funext k i
    unfold OpenObligations.Torus.Scaling.fscale
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hν.ne', Complex.ofReal_one, one_mul]
  rwa [e] at s

theorem shell_global {ν : ℝ} (hν : 0 < ν) {a h : Field} (Da : Data a) (H : Data h) {lam Φ0 X0 y0 K0 K1 Rb : ℝ}
    (lp : 0 < lam) (sh : ∀ k, a k ≠ 0 → modeSq k = lam)
    (hΦ : ∀ F : Finset Mode, ∑ k ∈ F, em (lerayField (nonlin a)) k / rho k ≤ Φ0) (hX : ∑' k, em a k ≤ X0)
    (K00 : 0 < K0) (m0 : 0 < mK K0 K1) (y00 : 0 ≤ y0) (y0R : y0 < Rb) (cR : 385 / 1000 * Rb < 1)
    (gap : LL K0 K1 y0 + 1 ≤ LL K0 K1 Rb) (k0 : Φ0 ≤ K0 * (8 * π ^ 2 * lam) * ν ^ 2)
    (k1 : X0 ^ 2 ≤ 4 * K1 * (8 * π ^ 2 * lam) * ν ^ 2) (hy : Yh h ≤ ν * y0) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T (a + h) u := by
  refine lift_viscosity hν ?_
  have split : fscale ν⁻¹ (a + h) = fscale ν⁻¹ a + fscale ν⁻¹ h := by
    funext k i
    unfold OpenObligations.Torus.Scaling.fscale
    simp only [Pi.add_apply, mul_add]
  rw [split]
  have νi : 0 < ν⁻¹ := inv_pos.2 hν
  have n2 : 0 < ν ^ 2 := by positivity
  refine shell_unit (Φ0 := Φ0 / ν ^ 2) (X0 := X0 / ν) (data_scale ν⁻¹ Da) (data_scale ν⁻¹ H) lp
    (fun k hk => sh k fun c => hk ?_) (fun F => ?_) ?_ K00 m0 y00 y0R cR gap ?_ ?_ ?_
  · funext i
    unfold OpenObligations.Torus.Scaling.fscale
    rw [c]; simp
  · have e : ∀ k, em (lerayField (nonlin (fscale ν⁻¹ a))) k = (ν⁻¹) ^ 2 * em (lerayField (nonlin a)) k := fun k => by
      rw [OpenObligations.Torus.Scaling.nonlin_fscale, OpenObligations.Torus.Scaling.lerayField_fscale, em_scale,
        abs_of_pos (pow_pos νi 2)]
    simp only [e, mul_div_assoc]
    rw [← Finset.mul_sum, inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hΦ F) n2.le
  · have e : ∀ k, em (fscale ν⁻¹ a) k = ν⁻¹ * em a k := fun k => by rw [em_scale, abs_of_pos νi]
    simp only [e]
    rw [tsum_mul_left, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hX hν.le
  · rw [div_le_iff₀ n2]; exact k0
  · rw [div_pow, div_le_iff₀ n2]; exact k1
  · rw [Yh_scale, abs_of_pos νi, inv_mul_le_iff₀ hν]; exact hy

def tri (c : Fin 3 → ℂ) : Field := fun k a =>
  if k = mm (a + 2, true) then c a / 2 else if k = mm (a + 2, false) then star (c a) / 2 else 0

lemma tri_out {c : Fin 3 → ℂ} {k : Mode} (h : k ∉ Jacobs.Geometry.Cyclic.six) : tri c k = 0 := by
  funext a
  unfold tri
  rw [if_neg fun e => h (Finset.mem_image.2 ⟨_, Finset.mem_univ _, e.symm⟩),
    if_neg fun e => h (Finset.mem_image.2 ⟨_, Finset.mem_univ _, e.symm⟩)]
  rfl

lemma tri_mm (c : Fin 3 → ℂ) (i : Fin 3) (b : Bool) (a : Fin 3) :
    tri c (mm (i, b)) a = if a = i + 1 then (cond b (c a) (star (c a))) / 2 else 0 := by
  have n : ∀ i a : Fin 3, i = a + 2 ↔ a = i + 1 := by decide
  unfold tri
  simp only [mm_inj.eq_iff, Prod.mk.injEq, n]
  cases b <;> by_cases h : a = i + 1 <;> simp [h]

lemma vE_tri (c : Fin 3 → ℂ) (i : Fin 3) (b : Bool) :
    vE (tri c (mm (i, b))) = ((cond b (c (i + 1)) (star (c (i + 1)))) / 2) • EuclideanSpace.single (i + 1) (1 : ℂ) := by
  refine PiLp.ext fun a => ?_
  rw [vE_apply, PiLp.smul_apply, EuclideanSpace.single_apply, tri_mm]
  split_ifs with h
  · subst h; simp
  · simp

lemma norm_zb (z : ℂ) (b : Bool) : ‖(cond b z (star z)) / 2‖ = ‖z‖ / 2 := by
  cases b <;> simp

lemma em_tri (c : Fin 3 → ℂ) (x : Fin 3 × Bool) : em (tri c) (mm x) = ‖c (x.1 + 1)‖ / 2 := by
  obtain ⟨i, b⟩ := x
  rw [← norm_vE, vE_tri, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, norm_zb]

lemma em_tri_out {c : Fin 3 → ℂ} {k : Mode} (h : k ∉ Jacobs.Geometry.Cyclic.six) : em (tri c) k = 0 := by
  rw [← norm_vE, tri_out h]; exact norm_zero

lemma se_tri (c : Fin 3 → ℂ) : Summable (em (tri c)) := summable_of_ne_finset_zero (s := Jacobs.Geometry.Cyclic.six) fun _ h => em_tri_out h

lemma x0_tri (c : Fin 3 → ℂ) : ∑' k, em (tri c) k = ‖c 0‖ + ‖c 1‖ + ‖c 2‖ := by
  rw [tsum_six _ (fun k h => em_tri_out h)]
  simp [em_tri, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

lemma Yh_tri (c : Fin 3 → ℂ) : Yh (tri c) = (‖c 0‖ + ‖c 1‖ + ‖c 2‖) / (2 * π) := by
  unfold Yh
  rw [tsum_six _ (fun k h => by rw [em_tri_out h, zero_div])]
  simp [em_tri, rho_mm, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

lemma mm_neg (i : Fin 3) (b : Bool) : -mm (i, b) = mm (i, !b) := by
  unfold mm
  cases b <;> simp [← Pi.single_neg]

lemma data_tri (c : Fin 3 → ℂ) : Data (tri c) where
  smooth r i := summable_of_ne_finset_zero (s := Jacobs.Geometry.Cyclic.six) fun k h => by simp [tri_out h]
  div k := by
    by_cases hk : k ∈ Jacobs.Geometry.Cyclic.six
    · obtain ⟨⟨j, b⟩, -, rfl⟩ := Finset.mem_image.1 hk
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [tri_mm]
      split_ifs with h
      · have n : ∀ j : Fin 3, j + 1 ≠ j := by decide
        have z : mm (j, b) i = 0 := by rw [h]; exact Pi.single_eq_of_ne (n j) _
        rw [z]; simp
      · rw [mul_zero]
    · rw [tri_out hk]; simp
  real k i := by
    by_cases hk : k ∈ Jacobs.Geometry.Cyclic.six
    · obtain ⟨⟨j, b⟩, -, rfl⟩ := Finset.mem_image.1 hk
      rw [mm_neg, tri_mm, tri_mm]
      split_ifs
      · cases b <;> simp
      · simp
    · have hn : -k ∉ Jacobs.Geometry.Cyclic.six := fun c' => by
        obtain ⟨⟨j, b⟩, -, e⟩ := Finset.mem_image.1 c'
        refine hk (Finset.mem_image.2 ⟨(j, !b), Finset.mem_univ _, ?_⟩)
        rw [← mm_neg, e, neg_neg]
      rw [tri_out hk, tri_out hn]; simp
  mean := by
    refine tri_out ?_
    decide

lemma shell_tri (c : Fin 3 → ℂ) : ∀ k, tri c k ≠ 0 → modeSq k = 1 := by
  intro k hk
  by_cases h : k ∈ Jacobs.Geometry.Cyclic.six
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
    exact modeSq_mm x
  · exact absurd (tri_out h) hk

lemma Tm_tri (c : Fin 3 → ℂ) (i j : Fin 3) (b b' : Bool) :
    Tm (tri c) (tri c) (mm (i, b)) (mm (j, b'))
      ≤ if i = j then 0 else ‖c (i + 1)‖ * ‖c (j + 1)‖ / 4 / Real.sqrt 2 := by
  unfold Tm
  rw [vE_tri, vE_tri]
  obtain ⟨K, hK⟩ : ∃ K, K = kv (mm (i, b)) + kv (mm (j, b')) := ⟨_, rfl⟩
  obtain ⟨z1, h1⟩ : ∃ z : ℂ, z = (cond b (c (i + 1)) (star (c (i + 1)))) / 2 := ⟨_, rfl⟩
  obtain ⟨z2, h2⟩ : ∃ z : ℂ, z = (cond b' (c (j + 1)) (star (c (j + 1)))) / 2 := ⟨_, rfl⟩
  rw [← h1, ← h2]
  have ip : ∀ (l : Fin 3) (w : ℂ), ⟪K, w • EuclideanSpace.single l (1:ℂ)⟫
      = w * (((mm (i, b) l : ℤ) : ℂ) + ((mm (j, b') l : ℤ) : ℂ)) := by
    intro l w
    rw [inner_smul_right, EuclideanSpace.inner_single_right, hK, one_mul, PiLp.add_apply, kv_apply, kv_apply,
      map_add, map_intCast, map_intCast]
  have z : ∀ (i : Fin 3) (b : Bool), mm (i, b) (i + 1) = 0 := fun i b => by
    have n : ∀ j : Fin 3, j + 1 ≠ j := by decide
    exact Pi.single_eq_of_ne (n i) _
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]
    have p0 : pairv K (z1 • EuclideanSpace.single (i + 1) (1:ℂ)) (z2 • EuclideanSpace.single (i + 1) (1:ℂ)) = 0 := by
      unfold Jacobs.Geometry.Pair.pairv
      rw [ip, ip, z, z]; simp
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
    have n1 : ‖z1‖ = ‖c (i + 1)‖ / 2 := by rw [h1, norm_zb]
    have n2 : ‖z2‖ = ‖c (j + 1)‖ / 2 := by rw [h2, norm_zb]
    have sg : ∀ (l : Fin 3) (b : Bool), ‖((mm (l, b) l : ℤ) : ℂ)‖ = 1 := fun l b => by
      unfold mm; cases b <;> simp
    have np : ‖pairv K (z1 • EuclideanSpace.single (i + 1) (1:ℂ)) (z2 • EuclideanSpace.single (j + 1) (1:ℂ))‖
        = ‖c (i + 1)‖ * ‖c (j + 1)‖ / 4 := by
      unfold Jacobs.Geometry.Pair.pairv
      rw [ip, ip, z i b, z j b']
      simp only [Int.cast_zero, zero_add, add_zero]
      rcases cs with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · have q2 : mm (i, b) (j + 1) = 0 := Pi.single_eq_of_ne (Ne.symm c2) _
        have s1 : ‖((mm (j, b') (i + 1) : ℤ) : ℂ)‖ = 1 := by rw [← c1]; exact sg j b'
        rw [q2]
        simp only [Int.cast_zero, mul_zero, zero_smul, add_zero]
        rw [norm_smul, norm_mul, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, s1, mul_one, n1, n2]
        ring
      · have q1 : mm (j, b') (i + 1) = 0 := Pi.single_eq_of_ne (Ne.symm c1) _
        have s2 : ‖((mm (i, b) (j + 1) : ℤ) : ℂ)‖ = 1 := by rw [← c2]; exact sg i b
        rw [q1]
        simp only [Int.cast_zero, mul_zero, zero_smul, zero_add]
        rw [norm_smul, norm_mul, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, s2, mul_one, n1, n2]
        ring
    unfold Jacobs.Geometry.Pair.Tp
    rw [← hK, nK]
    exact div_le_div_of_nonneg_right ((Jacobs.Geometry.Pair.pr_le _ _).trans_eq np) (Real.sqrt_nonneg _)

def P3 (c : Fin 3 → ℂ) : ℝ := ‖c 0‖ * ‖c 1‖ + ‖c 1‖ * ‖c 2‖ + ‖c 2‖ * ‖c 0‖

lemma NN_tri (c : Fin 3 → ℂ) : NN (tri c) (tri c) ≤ 2 * P3 c / Real.sqrt 2 := by
  have e : NN (tri c) (tri c) = ∑ x : Fin 3 × Bool, ∑ y : Fin 3 × Bool, Tm (tri c) (tri c) (mm x) (mm y) := by
    unfold NN
    rw [tsum_eq_sum (s := Jacobs.Geometry.Cyclic.six ×ˢ Jacobs.Geometry.Cyclic.six), Finset.sum_product]
    · unfold Jacobs.Geometry.Cyclic.six
      rw [Finset.sum_image fun a _ b _ h => mm_inj h]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_image fun a _ b _ h => mm_inj h
    · intro z hz
      rw [Finset.mem_product, not_and_or] at hz
      have zero : ∀ k ∉ Jacobs.Geometry.Cyclic.six, vE (tri c k) = 0 := fun k hk => by rw [tri_out hk]; rfl
      rcases hz with h | h
      · unfold Tm; rw [zero _ h]; exact Tp_zero _ _ _
      · rw [Tm_comm]; unfold Tm; rw [zero _ h]; exact Tp_zero _ _ _
  rw [e]
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Tm_tri c x.1 y.1 x.2 y.2).trans (le_of_eq ?_)
  unfold P3
  simp [Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

lemma src_tri (c : Fin 3 → ℂ) (F : Finset Mode) :
    ∑ k ∈ F, em (lerayField (nonlin (tri c))) k / rho k ≤ P3 c / Real.sqrt 2 := by
  have h1 : ∑ k ∈ F, em (lerayField (nonlin (tri c))) k / rho k ≤ (1 / 2) * NN (tri c) (tri c) := by
    refine (Finset.sum_le_sum (g := fun k => (1 / 2) * ∑' j, Tm (tri c) (tri c) j (k - j))
      fun k _ => source_le (data_tri c).div (se_tri c) k).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (pairsum (se_tri c) F) (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left (NN_tri c) (by norm_num : (0:ℝ) ≤ 1 / 2)
  have e : (1 / 2 : ℝ) * (2 * P3 c / Real.sqrt 2) = P3 c / Real.sqrt 2 := by ring
  linarith

theorem three_global {ν y0 K0 K1 Rb : ℝ} (hν : 0 < ν) (c : Fin 3 → ℂ) {h : Field} (H : Data h)
    (K00 : 0 < K0) (m0 : 0 < mK K0 K1) (y00 : 0 ≤ y0) (y0R : y0 < Rb) (cR : 385 / 1000 * Rb < 1)
    (gap : LL K0 K1 y0 + 1 ≤ LL K0 K1 Rb) (k0 : P3 c / Real.sqrt 2 ≤ K0 * (8 * π ^ 2) * ν ^ 2)
    (k1 : (‖c 0‖ + ‖c 1‖ + ‖c 2‖) ^ 2 ≤ 4 * K1 * (8 * π ^ 2) * ν ^ 2) (hy : Yh h ≤ ν * y0) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T (tri c + h) u :=
  shell_global hν (data_tri c) H (lam := 1) one_pos (shell_tri c) (src_tri c) (x0_tri c).le K00 m0 y00 y0R cR gap
    (by rw [mul_one]; exact k0) (by rw [mul_one]; exact k1) hy

theorem three_solTorus {ν y0 K0 K1 Rb : ℝ} (hν : 0 < ν) (c : Fin 3 → ℂ) {h : Field} (H : Data h)
    (K00 : 0 < K0) (m0 : 0 < mK K0 K1) (y00 : 0 ≤ y0) (y0R : y0 < Rb) (cR : 385 / 1000 * Rb < 1)
    (gap : LL K0 K1 y0 + 1 ≤ LL K0 K1 Rb) (k0 : P3 c / Real.sqrt 2 ≤ K0 * (8 * π ^ 2) * ν ^ 2)
    (k1 : (‖c 0‖ + ‖c 1‖ + ‖c 2‖) ^ 2 ≤ 4 * K1 * (8 * π ^ 2) * ν ^ 2) (hy : Yh h ≤ ν * y0) :
    Clay.NavierStokes.SolTorus ν (synth (tri c + h)) Clay.NavierStokes.zeroForce :=
  Jacobs.Geometry.Middle.solTorus_synth_of_global hν (data_sum (data_tri c) H)
    (three_global hν c H K00 m0 y00 y0R cR gap k0 k1 hy)

theorem synth_tri (c : Fin 3 → ℂ) (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    synth (tri c) x a = (c a * Complex.exp (2 * π * Complex.I * (x (a + 2) : ℂ))).re := by
  have pq : mm (a + 2, true) ≠ mm (a + 2, false) := fun e => by
    have := mm_inj e
    simp at this
  show (∑' k : Mode, tri c k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))).re = _
  rw [tsum_eq_sum (s := {mm (a + 2, true), mm (a + 2, false)}), Finset.sum_pair pq]
  swap
  · intro k hk
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    unfold tri
    rw [if_neg hk.1, if_neg hk.2, zero_mul]
  have ph : ∀ s : ℤ, ∑ i, (((Pi.single (a + 2) s : Mode) i : ℤ) : ℂ) * (x i : ℂ) = (s : ℂ) * (x (a + 2) : ℂ) := by
    intro s
    rw [Finset.sum_eq_single (a + 2)]
    · rw [Pi.single_eq_same]
    · intro j _ h; rw [Pi.single_eq_of_ne h]; simp
    · simp
  have e1 : tri c (mm (a + 2, true)) a = c a / 2 := by unfold tri; rw [if_pos rfl]
  have e2 : tri c (mm (a + 2, false)) a = star (c a) / 2 := by
    unfold tri; rw [if_neg pq.symm, if_pos rfl]
  have p1 : ∑ i, ((mm (a + 2, true) i : ℤ) : ℂ) * (x i : ℂ) = (x (a + 2) : ℂ) := by
    have := ph 1
    simpa [mm] using this
  have p2 : ∑ i, ((mm (a + 2, false) i : ℤ) : ℂ) * (x i : ℂ) = -(x (a + 2) : ℂ) := by
    have := ph (-1)
    simpa [mm] using this
  rw [e1, e2, p1, p2]
  have cj : star (c a) / 2 * Complex.exp (2 * π * Complex.I * -(x (a + 2) : ℂ))
      = (starRingEnd ℂ) (c a / 2 * Complex.exp (2 * π * Complex.I * (x (a + 2) : ℂ))) := by
    rw [map_mul, map_div₀, ← Complex.exp_conj, map_mul, map_mul, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofReal]
    have two : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
    rw [two, Complex.star_def]
    congr 2
    ring
  rw [cj, Complex.add_re, Complex.conj_re]
  have : c a / 2 * Complex.exp (2 * π * Complex.I * (x (a + 2) : ℂ))
      = (c a * Complex.exp (2 * π * Complex.I * (x (a + 2) : ℂ))) / 2 := by ring
  rw [this, Complex.div_ofNat_re]
  ring

theorem synth_tri_add (c : Fin 3 → ℂ) {h : Field} (H : Data h) (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    synth (tri c + h) x a = (c a * Complex.exp (2 * π * Complex.I * (x (a + 2) : ℂ))).re + synth h x a := by
  rw [← synth_tri c x a]
  show (∑' k : Mode, (tri c + h) k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))).re
    = (∑' k : Mode, tri c k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))).re
      + (∑' k : Mode, h k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))).re
  rw [← Complex.add_re, ← (summable_wave (se_tri c) x a).tsum_add (summable_wave (data_summable H).2.1 x a)]
  congr 1
  exact tsum_congr fun k => by rw [Pi.add_apply, Pi.add_apply, add_mul]

def cN (ν : ℝ) : Fin 3 → ℂ := ![((7 * ν : ℝ) : ℂ), ((7 * ν : ℝ) : ℂ), ((3 * ν : ℝ) : ℂ)]

lemma nc {ν : ℝ} (hν : 0 < ν) : ‖cN ν 0‖ = 7 * ν ∧ ‖cN ν 1‖ = 7 * ν ∧ ‖cN ν 2‖ = 3 * ν := by
  have a : ∀ r : ℝ, 0 ≤ r → ‖((r : ℝ) : ℂ)‖ = r := fun r hr => by
    rw [Complex.norm_real, Real.norm_of_nonneg hr]
  exact ⟨a _ (by positivity), a _ (by positivity), a _ (by positivity)⟩

lemma gap773 : LL (815 / 1000) (9151 / 10000) (7 / 200) + 1 ≤ LL (815 / 1000) (9151 / 10000) (2595 / 1000) := by
  have l : (10687:ℝ) / 10000 ≤ Real.log (1 + mK (815 / 1000) (9151 / 10000) * (2595 / 1000) / (815 / 1000)) := by
    refine log_low (s := 687 / 10000) (by unfold mK; norm_num) (by norm_num) ?_
    have h := Real.exp_bound' (x := 687 / 10000) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    have m := mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2.7182818286)
    refine m.trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    unfold mK; norm_num
  have u : Real.log (1 + mK (815 / 1000) (9151 / 10000) * (7 / 200) / (815 / 1000)) ≤ 2551 / 100000 :=
    log_up (by unfold mK; norm_num) (by norm_num) (by unfold mK; norm_num)
  refine gap_of (by norm_num) (by unfold mK; norm_num) l u ?_
  unfold mK; norm_num

lemma k773 {ν : ℝ} (hν : 0 < ν) : P3 (cN ν) / Real.sqrt 2 ≤ 815 / 1000 * (8 * π ^ 2) * ν ^ 2
    ∧ (‖cN ν 0‖ + ‖cN ν 1‖ + ‖cN ν 2‖) ^ 2 ≤ 4 * (9151 / 10000) * (8 * π ^ 2) * ν ^ 2 := by
  obtain ⟨n0, n1, n2⟩ := nc hν
  have p := Real.pi_gt_d6
  have p2 : (3.141592:ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) p.le 2
  have s : (1414213:ℝ) / 1000000 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have v2 : (0:ℝ) ≤ ν ^ 2 := sq_nonneg _
  constructor
  · unfold P3
    rw [n0, n1, n2, div_le_iff₀ (by positivity)]
    have m := mul_le_mul p2 s (by norm_num) (by positivity)
    have c : (91:ℝ) ≤ 815 / 1000 * (8 * π ^ 2) * Real.sqrt 2 := by norm_num at m ⊢; nlinarith
    have h := mul_le_mul_of_nonneg_right c v2
    nlinarith
  · rw [n0, n1, n2]
    have c : (289:ℝ) ≤ 4 * (9151 / 10000) * (8 * π ^ 2) := by norm_num at p2 ⊢; nlinarith
    have h := mul_le_mul_of_nonneg_right c v2
    nlinarith

theorem named_solTorus3 {ν : ℝ} (hν : 0 < ν) {h : Field} (H : Data h) (hy : Yh h ≤ 7 * ν / 200) :
    Clay.NavierStokes.SolTorus ν (synth (tri (cN ν) + h)) Clay.NavierStokes.zeroForce :=
  three_solTorus hν (cN ν) H (y0 := 7 / 200) (K0 := 815 / 1000) (K1 := 9151 / 10000) (Rb := 2595 / 1000)
    (by norm_num) (by unfold mK; norm_num) (by norm_num) (by norm_num) (by norm_num) gap773 (k773 hν).1 (k773 hν).2
    (by linarith)

theorem named_solTorus40 {ν : ℝ} (hν : 0 < ν) {h : Field} (H : Data h) (hy : Yh h ≤ ν / 40) :
    Clay.NavierStokes.SolTorus ν (synth (tri (cN ν) + h)) Clay.NavierStokes.zeroForce :=
  named_solTorus3 hν H (by linarith)

theorem named_field (ν : ℝ) {h : Field} (H : Data h) (x : EuclideanSpace ℝ (Fin 3)) :
    synth (tri (cN ν) + h) x 0 = 7 * ν * Real.cos (2 * π * x 2) + synth h x 0
    ∧ synth (tri (cN ν) + h) x 1 = 7 * ν * Real.cos (2 * π * x 0) + synth h x 1
    ∧ synth (tri (cN ν) + h) x 2 = 3 * ν * Real.cos (2 * π * x 1) + synth h x 2 := by
  have e : ∀ (r θ : ℝ), (((r : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * (θ : ℂ))).re
      = r * Real.cos (2 * π * θ) := by
    intro r θ
    have a : (2 * π * Complex.I * (θ : ℂ)) = ((2 * π * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [a, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  refine ⟨?_, ?_, ?_⟩
  · rw [synth_tri_add _ H, show cN ν 0 = ((7 * ν : ℝ) : ℂ) from rfl, e]; rfl
  · rw [synth_tri_add _ H, show cN ν 1 = ((7 * ν : ℝ) : ℂ) from rfl, e]; rfl
  · rw [synth_tri_add _ H, show cN ν 2 = ((3 * ν : ℝ) : ℂ) from rfl, e]; rfl

lemma uA_eq_tri (B : ℝ) : uA B = tri (fun _ => (B : ℂ)) := by
  funext k a
  unfold uA tri
  have t : mm (a + 2, true) = Pi.single (a + 2) 1 := rfl
  have f : mm (a + 2, false) = Pi.single (a + 2) (-1) := rfl
  rw [t, f]
  by_cases h1 : k = Pi.single (a + 2) 1
  · rw [if_pos (Or.inl h1), if_pos h1]; push_cast; rfl
  by_cases h2 : k = Pi.single (a + 2) (-1)
  · rw [if_pos (Or.inr h2), if_neg h1, if_pos h2, Complex.star_def, Complex.conj_ofReal]; push_cast; rfl
  rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h1, if_neg h2]

lemma tri_sub (c d : Fin 3 → ℂ) : tri c - tri d = tri (c - d) := by
  funext k a
  show tri c k a - tri d k a = tri (c - d) k a
  unfold tri
  split_ifs
  · rw [Pi.sub_apply, sub_div]
  · rw [Pi.sub_apply, star_sub, sub_div]
  · rw [sub_zero]

lemma Yh_tri_le {f h : Field} (Df : Data f) (H : Data h) : Yh f - Yh h ≤ Yh (f + h) := by
  have a := (data_summable Df).2.2
  have b := (data_summable H).2.2
  have c := (data_summable (data_sum Df H)).2.2
  have le : ∀ k, em f k / rho k ≤ em (f + h) k / rho k + em h k / rho k := by
    intro k
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Jacobs.Geometry.HighSelf.rho_nn k)
    rw [← norm_vE, ← norm_vE, ← norm_vE]
    have e : vE (f k) = vE ((f + h) k) - vE (h k) := by
      rw [Pi.add_apply, vE_add, add_sub_cancel_right]
    rw [e]; exact norm_sub_le _ _
  have s := a.tsum_le_tsum le (c.add b)
  rw [c.tsum_add b] at s
  unfold Yh
  linarith

lemma em_small {h : Field} (H : Data h) (i : Fin 3) (b : Bool) : em h (mm (i, b)) ≤ 2 * π * Yh h := by
  have s := (data_summable H).2.2.le_tsum (mm (i, b)) fun k _ =>
    div_nonneg (Jacobs.Geometry.HighSelf.em_nn _ _) (Jacobs.Geometry.HighSelf.rho_nn k)
  rw [rho_mm] at s
  change _ ≤ Yh h at s
  rw [div_le_iff₀ (by positivity)] at s
  linarith

lemma mode_grad {f : Field} (D : Data f) (i : Fin 3) (b : Bool) :
    4 * π ^ 2 * em f (mm (i, b)) ^ 2 ≤ gradSq f := by
  have s := (Jacobs.Geometry.Agmon.summable_grad (D.smooth 2)).le_tsum (mm (i, b)) fun k _ =>
    mul_nonneg (OpenObligations.Torus.Energy.waveSq_nn k) (OpenObligations.Torus.Energy.modeE_nn f k)
  have w : waveSq (mm (i, b)) = 4 * π ^ 2 := by unfold waveSq; rw [modeSq_mm, mul_one]
  rw [w, ← Jacobs.Geometry.HighSelf.em_sq] at s
  exact s

lemma mode_total {f : Field} (D : Data f) (k : Mode) : em f k ^ 2 ≤ Jacobs.Geometry.Transfer.total f := by
  rw [Jacobs.Geometry.HighSelf.em_sq]
  exact (Jacobs.Geometry.Transfer.summable_modeE (D.smooth 2)).le_tsum k fun j _ =>
    OpenObligations.Torus.Energy.modeE_nn f j

theorem named_outside3 {ν : ℝ} (hν : 0 < ν) {h : Field} (H : Data h) (hy : Yh h ≤ 7 * ν / 200) :
    3 * Real.sqrt 3 / 2 * ν < Yh (tri (cN ν) + h)
    ∧ (∀ B : ℝ, |B| ≤ 57 / 10 * ν → 63 * ν / 1000 < Yh ((tri (cN ν) + h) - uA B))
    ∧ (∀ n : Mode, n ≠ 0 → ∀ a : Field, Data a → Jacobs.Geometry.Selection.OnPlane n a →
        π ^ 2 * ν ^ 2 ≤ gradSq ((tri (cN ν) + h) - a))
    ∧ (∀ A : ℝ, π ^ 2 * ν ^ 2 ≤ gradSq ((tri (cN ν) + h) - Jacobs.Geometry.Eigen.eig A))
    ∧ 512 / 3 * π ^ 2 * ν ^ 4
        < Jacobs.Geometry.Transfer.total (tri (cN ν) + h) * gradSq (tri (cN ν) + h) := by
  obtain ⟨n0, n1, n2⟩ := nc hν
  have D := data_sum (data_tri (cN ν)) H
  have p3 := Real.pi_gt_d2
  have p4 := Real.pi_lt_d2
  have π0 := Real.pi_pos
  have hY0 := Yh_nn h
  have small : ∀ (i : Fin 3) (b : Bool), em h (mm (i, b)) ≤ 23 / 100 * ν := by
    intro i b
    refine (em_small H i b).trans ?_
    have a := mul_le_mul_of_nonneg_left hy (by positivity : (0:ℝ) ≤ 2 * π)
    have c := mul_le_mul_of_nonneg_right p4.le hν.le
    nlinarith
  have low : ∀ (f : Field) (i : Fin 3) (b : Bool),
      em f (mm (i, b)) - em h (mm (i, b)) ≤ em (f + h) (mm (i, b)) := by
    intro f i b
    rw [← norm_vE, ← norm_vE, ← norm_vE]
    have e : vE (f (mm (i, b))) = vE ((f + h) (mm (i, b))) - vE (h (mm (i, b))) := by
      rw [Pi.add_apply, vE_add, add_sub_cancel_right]
    have := norm_sub_le (vE ((f + h) (mm (i, b)))) (vE (h (mm (i, b))))
    rw [← e] at this
    linarith
  have big : ∀ (i : Fin 3) (b : Bool), 127 / 100 * ν ≤ em (tri (cN ν) + h) (mm (i, b)) := by
    intro i b
    have l := low (tri (cN ν)) i b
    rw [em_tri] at l
    have c : 3 * ν ≤ ‖cN ν (i + 1)‖ := by
      have q : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases q (i + 1) with e | e | e <;> rw [e]
      · rw [n0]; linarith
      · rw [n1]; linarith
      · rw [n2]
    have := small i b
    change (‖cN ν (i + 1)‖ / 2 - em h (mm (i, b)) ≤ _) at l
    linarith
  refine ⟨?_, fun B hB => ?_, fun n n00 a Da pa => ?_, fun A => ?_, ?_⟩
  · have l := Yh_tri_le (data_tri (cN ν)) H
    rw [Yh_tri, n0, n1, n2] at l
    have s3 : Real.sqrt 3 ≤ 17321 / 10000 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have key' : 3 * Real.sqrt 3 / 2 * ν + 7 * ν / 200 < (7 * ν + 7 * ν + 3 * ν) / (2 * π) := by
      rw [lt_div_iff₀ (by positivity)]
      have a : 3 * Real.sqrt 3 / 2 + 7 / 200 ≤ 26332 / 10000 := by linarith
      have b : 2 * π ≤ 630 / 100 := by linarith
      have c := mul_le_mul a b (by positivity) (by norm_num)
      have d : (3 * Real.sqrt 3 / 2 + 7 / 200) * (2 * π) < 17 := by nlinarith
      have e := mul_lt_mul_of_pos_right d hν
      nlinarith
    linarith
  · have e : (tri (cN ν) + h) - uA B = tri ((cN ν - fun _ : Fin 3 => (B : ℂ)) : Fin 3 → ℂ) + h := by
      rw [uA_eq_tri, ← tri_sub]; abel
    rw [e]
    have l := Yh_tri_le (data_tri ((cN ν - fun _ : Fin 3 => (B : ℂ)) : Fin 3 → ℂ)) H
    rw [Yh_tri] at l
    have B1 : B ≤ 57 / 10 * ν := (le_abs_self B).trans hB
    have d : ∀ (j : Fin 3) (r : ℝ), cN ν j = (r : ℂ) → r - B ≤ ‖((cN ν - fun _ : Fin 3 => (B : ℂ)) : Fin 3 → ℂ) j‖ := by
      intro j r e
      rw [Pi.sub_apply, e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    have d0 := d 0 (7 * ν) rfl
    have d1 := d 1 (7 * ν) rfl
    have d2 := norm_nonneg (((cN ν - fun _ : Fin 3 => (B : ℂ)) : Fin 3 → ℂ) 2)
    have s : 26 / 10 * ν ≤ ‖((cN ν - fun _ : Fin 3 => (B : ℂ)) : Fin 3 → ℂ) 0‖ + ‖((cN ν - fun _ : Fin 3 => (B : ℂ)) : Fin 3 → ℂ) 1‖
        + ‖((cN ν - fun _ : Fin 3 => (B : ℂ)) : Fin 3 → ℂ) 2‖ := by linarith
    have q : 41 / 100 * ν ≤ (‖((cN ν - fun _ : Fin 3 => (B : ℂ)) : Fin 3 → ℂ) 0‖ + ‖((cN ν - fun _ : Fin 3 => (B : ℂ)) : Fin 3 → ℂ) 1‖
        + ‖((cN ν - fun _ : Fin 3 => (B : ℂ)) : Fin 3 → ℂ) 2‖) / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      have c := mul_le_mul_of_nonneg_right p4.le hν.le
      nlinarith
    linarith
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 n00
    have dn : Jacobs.Geometry.Slab.dot n (mm (i, true)) ≠ 0 := by
      have e : Jacobs.Geometry.Slab.dot n (mm (i, true)) = n i := by
        unfold Jacobs.Geometry.Slab.dot mm
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · simp
      rw [e]; exact hi
    have a0 := pa _ dn
    have Dd : Data ((tri (cN ν) + h) - a) := by
      have e : (tri (cN ν) + h) - a = (tri (cN ν) + h) + fscale (-1) a := by
        funext k j
        show (tri (cN ν) + h) k j - a k j = (tri (cN ν) + h) k j + (((-1 : ℝ)) : ℂ) * a k j
        push_cast; ring
      rw [e]; exact data_sum D (data_scale (-1) Da)
    have g := mode_grad Dd i true
    have e : em ((tri (cN ν) + h) - a) (mm (i, true)) = em (tri (cN ν) + h) (mm (i, true)) := by
      rw [← norm_vE, ← norm_vE, Pi.sub_apply, a0, sub_zero]
    rw [e] at g
    have b := big i true
    have b' : ν / 2 ≤ em (tri (cN ν) + h) (mm (i, true)) := by linarith
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ν / 2) b' 2
    have m := mul_le_mul_of_nonneg_left sq (by positivity : (0:ℝ) ≤ 4 * π ^ 2)
    have id : 4 * π ^ 2 * (ν / 2) ^ 2 = π ^ 2 * ν ^ 2 := by ring
    linarith
  · have Dd : Data ((tri (cN ν) + h) - Jacobs.Geometry.Eigen.eig A) := by
      have e : (tri (cN ν) + h) - Jacobs.Geometry.Eigen.eig A
          = (tri (cN ν) + h) + fscale (-1) (Jacobs.Geometry.Eigen.eig A) := by
        funext k j
        show (tri (cN ν) + h) k j - Jacobs.Geometry.Eigen.eig A k j
          = (tri (cN ν) + h) k j + (((-1 : ℝ)) : ℂ) * Jacobs.Geometry.Eigen.eig A k j
        push_cast; ring
      rw [e]; exact data_sum D (data_scale (-1) (Jacobs.Geometry.Eigen.data_eig A))
    have g := mode_grad Dd 2 true
    have c1 : ‖((tri (cN ν) + h) - Jacobs.Geometry.Eigen.eig A) (mm (2, true)) 0‖
        ≤ em ((tri (cN ν) + h) - Jacobs.Geometry.Eigen.eig A) (mm (2, true)) := by
      rw [← norm_vE]
      exact PiLp.norm_apply_le (vE (((tri (cN ν) + h) - Jacobs.Geometry.Eigen.eig A) (mm (2, true)))) 0
    have te : tri (cN ν) (mm (2, true)) 0 = ((7 * ν / 2 : ℝ) : ℂ) := by
      rw [tri_mm]
      have q : (0 : Fin 3) = 2 + 1 := by decide
      rw [if_pos q]
      show ((7 * ν : ℝ) : ℂ) / 2 = _
      push_cast; ring
    have ee : Jacobs.Geometry.Eigen.eig A (mm (2, true)) 0 = -(Complex.I) * ((A / 2 : ℝ) : ℂ) := by
      unfold Jacobs.Geometry.Eigen.eig
      have q : mm (2, true) = Pi.single (0 + 2) 1 := rfl
      rw [if_pos q]
    have hc : ‖h (mm (2, true)) 0‖ ≤ em h (mm (2, true)) := by
      rw [← norm_vE]; exact PiLp.norm_apply_le (vE (h (mm (2, true)))) 0
    have r1 : 7 * ν / 2 ≤ ‖((7 * ν / 2 : ℝ) : ℂ) - -(Complex.I) * ((A / 2 : ℝ) : ℂ)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp
    have r2 := norm_sub_norm_le (((7 * ν / 2 : ℝ) : ℂ) - -(Complex.I) * ((A / 2 : ℝ) : ℂ)) (-(h (mm (2, true)) 0))
    rw [norm_neg, sub_neg_eq_add] at r2
    have val : ((tri (cN ν) + h) - Jacobs.Geometry.Eigen.eig A) (mm (2, true)) 0
        = ((7 * ν / 2 : ℝ) : ℂ) - -(Complex.I) * ((A / 2 : ℝ) : ℂ) + h (mm (2, true)) 0 := by
      show tri (cN ν) (mm (2, true)) 0 + h (mm (2, true)) 0 - Jacobs.Geometry.Eigen.eig A (mm (2, true)) 0 = _
      rw [te, ee]; ring
    rw [val] at c1
    have s := small 2 true
    have b' : ν / 2 ≤ em ((tri (cN ν) + h) - Jacobs.Geometry.Eigen.eig A) (mm (2, true)) := by linarith
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ν / 2) b' 2
    have m := mul_le_mul_of_nonneg_left sq (by positivity : (0:ℝ) ≤ 4 * π ^ 2)
    have id : 4 * π ^ 2 * (ν / 2) ^ 2 = π ^ 2 * ν ^ 2 := by ring
    linarith
  · have b : 3 * ν ≤ em (tri (cN ν) + h) (mm (2, true)) := by
      have l := low (tri (cN ν)) 2 true
      rw [em_tri] at l
      have q : (2 : Fin 3) + 1 = 0 := by decide
      change (‖cN ν ((2 : Fin 3) + 1)‖ / 2 - em h (mm (2, true)) ≤ _) at l
      rw [q, n0] at l
      have := small 2 true
      linarith
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 3 * ν) b 2
    have t := sq.trans (mode_total D (mm (2, true)))
    have g := mode_grad D 2 true
    have m := mul_le_mul_of_nonneg_left sq (by positivity : (0:ℝ) ≤ 4 * π ^ 2)
    have p := mul_le_mul t (m.trans g) (by positivity)
      ((sq_nonneg _).trans (mode_total D (mm (2, true))))
    have n4 : (0:ℝ) < π ^ 2 * ν ^ 4 := by positivity
    have id : (3 * ν) ^ 2 * (4 * π ^ 2 * (3 * ν) ^ 2) = 324 * (π ^ 2 * ν ^ 4) := by ring
    nlinarith

end Jacobs.Geometry.Reference

#print axioms Jacobs.Geometry.Reference.heat_gron
#print axioms Jacobs.Geometry.Reference.shell_global
#print axioms Jacobs.Geometry.Reference.three_solTorus
#print axioms Jacobs.Geometry.Reference.named_solTorus3
#print axioms Jacobs.Geometry.Reference.named_solTorus40
#print axioms Jacobs.Geometry.Reference.named_field
#print axioms Jacobs.Geometry.Reference.named_outside3
