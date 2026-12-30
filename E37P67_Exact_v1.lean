import E37P67_Shell_v1
import E37P62_Plane_v1

set_option autoImplicit false
set_option linter.all false

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation Jacobs.Geometry.Climb
open Jacobs.Geometry.HighSelf (em rho be dotm)
open Jacobs.Geometry.Cyclic Jacobs.Geometry.Disturbed
open OpenObligations.Torus.Scaling (fscale)
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Reference

lemma em_zero (k : Mode) : em (0 : Field) k = 0 := by rw [← norm_vE]; exact norm_zero

theorem around_global {a h : Field} (Da : Data a) (H : Data h) {R : ℝ → Field}
    (hR : ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T a R) {s : ℝ → ℝ}
    (sc : ∀ T : ℝ, 0 ≤ T → ContinuousOn s (Icc 0 T)) (s0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ s x)
    (hs : ∀ x : ℝ, 0 ≤ x → ∑' k, em (R x) k ≤ s x) {y0 q Is : ℝ} (q0 : 0 ≤ q) (cq : 385 / 1000 * q < 1)
    (hIs : ∀ T : ℝ, 0 ≤ T → ∫ x in (0:ℝ)..T, s x ^ 2 ≤ Is)
    (small : y0 * Real.exp (Is / (4 * (1 - 385 / 1000 * q))) < q) (hy : Yh h ≤ y0) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T (a + h) u := by
  have C : ∀ T : ℝ, 0 ≤ T → Ctl T a R (fun x => lerayField (nonlin (R x))) (fun _ => 0) s := by
    intro T hT
    have hu := hR T hT
    exact
      { init := hu.initial
        cls := fun x hx => by
          have c := cls_along one_pos hu Da hx
          exact ⟨c.div, c.real, c.mean⟩
        major := by
          obtain ⟨S, sS, _, hS⟩ := major hu Da
          exact ⟨S, sS, hS⟩
        cont := fun k i => mode_cont hT hu k i
        deriv := fun x hx k i => by
          have d := mode_deriv hu k i hx
          simpa only [one_mul] using d
        phic := continuousOn_const
        sc := sc T hT
        phi0 := fun _ _ => le_rfl
        s0 := fun x hx => s0 x hx.1
        src := fun x _ F => by
          refine le_of_eq (Finset.sum_eq_zero fun k _ => ?_)
          rw [sub_self, em_zero, zero_div]
        wiener := fun x hx => hs x hx.1 }
  refine global_gron Da H C (y0 := y0) (q := q) (Ip := 0) (Is := Is) q0 cq (fun T _ => by simp) hIs ?_ hy
  rwa [add_zero]

lemma partial_inv (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Finset.range N, 1 / ((n:ℝ) ^ 2 + 1) ≤ 13 / 6 - 1 / ((N:ℝ) - 1 / 2) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [Finset.sum_range_succ]
  | succ N hN ih =>
    rw [Finset.sum_range_succ]
    have n2 : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    have a : (0:ℝ) < (N:ℝ) - 1 / 2 := by linarith
    have b : (0:ℝ) < (N:ℝ) + 1 / 2 := by linarith
    have step : 1 / ((N:ℝ) ^ 2 + 1) ≤ 1 / ((N:ℝ) - 1 / 2) - 1 / ((N:ℝ) + 1 / 2) := by
      rw [div_sub_div _ _ a.ne' b.ne', div_le_div_iff₀ (by positivity) (mul_pos a b)]
      nlinarith
    have e : (((N + 1 : ℕ)) : ℝ) - 1 / 2 = (N:ℝ) + 1 / 2 := by push_cast; ring
    rw [e]
    linarith

lemma range_inv (N : ℕ) : ∑ n ∈ Finset.range N, 1 / ((n:ℝ) ^ 2 + 1) ≤ 13 / 6 := by
  have h := partial_inv (N + 2) (by omega)
  have a : (0:ℝ) ≤ 1 / (((N + 2 : ℕ) : ℝ) - 1 / 2) := by
    refine div_nonneg zero_le_one ?_
    push_cast
    have : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
    linarith
  have m : ∑ n ∈ Finset.range N, 1 / ((n:ℝ) ^ 2 + 1) ≤ ∑ n ∈ Finset.range (N + 2), 1 / ((n:ℝ) ^ 2 + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun n _ _ => by positivity
  linarith

lemma int_inv : Summable (fun m : ℤ => 1 / ((m:ℝ) ^ 2 + 1)) ∧ ∑' m : ℤ, 1 / ((m:ℝ) ^ 2 + 1) ≤ 10 / 3 := by
  have s1 : Summable fun n : ℕ => 1 / ((n:ℝ) ^ 2 + 1) :=
    summable_of_sum_range_le (fun n => by positivity) range_inv
  have t1 : ∑' n : ℕ, 1 / ((n:ℝ) ^ 2 + 1) ≤ 13 / 6 := Real.tsum_le_of_sum_range_le (fun n => by positivity) range_inv
  have s2 : Summable fun n : ℕ => 1 / ((((n + 1 : ℕ)) : ℝ) ^ 2 + 1) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / ((n:ℝ) ^ 2 + 1)) 1).2 s1
  have t2 : ∑' n : ℕ, 1 / ((((n + 1 : ℕ)) : ℝ) ^ 2 + 1) ≤ 7 / 6 := by
    have h := s1.tsum_eq_zero_add
    have z : 1 / (((0 : ℕ) : ℝ) ^ 2 + 1) = 1 := by norm_num
    rw [z] at h
    linarith
  have e1 : (fun n : ℕ => 1 / ((((n : ℤ)) : ℝ) ^ 2 + 1)) = fun n : ℕ => 1 / ((n:ℝ) ^ 2 + 1) := by
    funext n; push_cast; ring
  have e2 : (fun n : ℕ => 1 / ((((-((n : ℤ) + 1) : ℤ)) : ℝ) ^ 2 + 1))
      = fun n : ℕ => 1 / ((((n + 1 : ℕ)) : ℝ) ^ 2 + 1) := by
    funext n; push_cast; ring
  have h1 : HasSum (fun n : ℕ => 1 / ((((n : ℤ)) : ℝ) ^ 2 + 1)) (∑' n : ℕ, 1 / ((n:ℝ) ^ 2 + 1)) := by
    rw [e1]; exact s1.hasSum
  have h2 : HasSum (fun n : ℕ => 1 / ((((-((n : ℤ) + 1) : ℤ)) : ℝ) ^ 2 + 1))
      (∑' n : ℕ, 1 / ((((n + 1 : ℕ)) : ℝ) ^ 2 + 1)) := by
    rw [e2]; exact s2.hasSum
  have h := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ => 1 / ((m:ℝ) ^ 2 + 1)) h1 h2
  refine ⟨h.summable, ?_⟩
  rw [h.tsum_eq]
  linarith

def c0 (B C : ℂ) : Fin 3 → ℂ := ![0, B, C]

def Sx : Finset Mode := {mm (0, true), mm (0, false)}
def Ry : Finset Mode := {mm (1, true), mm (1, false)}

lemma corner_eq (B C : ℂ) :
    Jacobs.Geometry.Duration.shearD (fun k => tri (c0 B C) k 1) (fun k => tri (c0 B C) k 2) = tri (c0 B C) := by
  funext k a
  have q : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  rcases q with rfl | rfl | rfl
  · rw [Jacobs.Geometry.Duration.shearD_0]
    unfold tri c0
    simp
  · rw [Jacobs.Geometry.Duration.shearD_1]
  · rw [Jacobs.Geometry.Duration.shearD_2]

lemma V_off (B C : ℂ) {k : Mode} (h : k ∉ Sx) : tri (c0 B C) k 1 = 0 := by
  unfold Sx at h
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  have q : (1 : Fin 3) + 2 = 0 := by decide
  unfold tri
  rw [q, if_neg h.1, if_neg h.2]

lemma w_off (B C : ℂ) {k : Mode} (h : k ∉ Ry) : tri (c0 B C) k 2 = 0 := by
  unfold Ry at h
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  have q : (2 : Fin 3) + 2 = 1 := by decide
  unfold tri
  rw [q, if_neg h.1, if_neg h.2]

lemma V_norm (B C : ℂ) {k : Mode} (h : k ∈ Sx) : ‖tri (c0 B C) k 1‖ = ‖B‖ / 2 := by
  unfold Sx at h
  rw [Finset.mem_insert, Finset.mem_singleton] at h
  have q : (1 : Fin 3) = 0 + 1 := by decide
  have e : c0 B C 1 = B := rfl
  rcases h with rfl | rfl <;> rw [tri_mm, if_pos q, e, norm_zb]

lemma corner_shear (B C : ℂ) : Jacobs.Geometry.Duration.Shear Sx Ry (fun k => tri (c0 B C) k 1)
    (fun k => tri (c0 B C) k 2) where
  Voff k hk := V_off B C hk
  woff k hk := w_off B C hk
  Vline := by
    intro k hk
    unfold Sx at hk
    rw [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> decide
  wplane := by
    intro k hk
    unfold Ry at hk
    rw [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> decide
  Sneg := by
    intro k hk
    unfold Sx at hk ⊢
    rw [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    rcases hk with rfl | rfl
    · right; rw [mm_neg]; rfl
    · left; rw [mm_neg]; rfl
  Vreal k := (data_tri (c0 B C)).real k 1
  wreal k := (data_tri (c0 B C)).real k 2
  Vmean := congrFun (data_tri (c0 B C)).mean 1
  wmean := congrFun (data_tri (c0 B C)).mean 2

lemma total_tri (c : Fin 3 → ℂ) :
    Jacobs.Geometry.Transfer.total (tri c) = (‖c 0‖ ^ 2 + ‖c 1‖ ^ 2 + ‖c 2‖ ^ 2) / 2 := by
  unfold Jacobs.Geometry.Transfer.total
  have h : ∀ k ∉ Jacobs.Geometry.Cyclic.six, modeE (tri c) k = 0 := fun k hk => by
    unfold modeE; rw [tri_out hk]; simp
  rw [tsum_six _ h]
  have e : ∀ x : Fin 3 × Bool, modeE (tri c) (mm x) = (‖c (x.1 + 1)‖ / 2) ^ 2 := fun x => by
    rw [← Jacobs.Geometry.HighSelf.em_sq, em_tri]
  simp only [e]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

section corner

variable {B C : ℂ} {T : ℝ} {U : ℝ → Field} (hT : 0 ≤ T) (hu : MildSolution 2 1 T (tri (c0 B C)) U)
include hT hu

lemma shape {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    (∀ k : Mode, k 2 ≠ 0 → U t k = 0) ∧ (∀ k, U t k 0 = 0)
      ∧ (∀ k, U t k 1 = (heatMult 1 t k : ℂ) * tri (c0 B C) k 1) := by
  have hu' : MildSolution 2 1 T (Jacobs.Geometry.Duration.shearD (fun k => tri (c0 B C) k 1)
      (fun k => tri (c0 B C) k 2)) U := by rw [corner_eq]; exact hu
  exact Jacobs.Geometry.Duration.along (corner_shear B C) one_pos hu' ht

lemma source {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (k : Mode) :
    lerayField (nonlin (U t)) k 2 = (2 * π * Complex.I) * (((k 1 : ℤ)) : ℂ)
      * ∑ j ∈ Sx, (heatMult 1 t j : ℂ) * tri (c0 B C) j 1 * U t (k - j) 2 := by
  obtain ⟨pl, u0, u1⟩ := shape hT hu ht
  have line : ∀ j ∈ Sx, j 1 = 0 ∧ j 2 = 0 := (corner_shear B C).Vline
  have nl : nonlin (U t) k 2 = (2 * π * Complex.I) * (((k 1 : ℤ)) : ℂ)
      * ∑ j ∈ Sx, (heatMult 1 t j : ℂ) * tri (c0 B C) j 1 * U t (k - j) 2 := by
    unfold nonlin
    rw [mul_assoc (2 * π * Complex.I), Finset.mul_sum]
    congr 1
    rw [tsum_eq_sum (s := Sx)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨j1, j2⟩ := line j hj
      by_cases z : (k - j) 2 = 0
      · have e1 : (k - j) 1 = k 1 := by rw [Pi.sub_apply, j1, sub_zero]
        rw [Fin.sum_univ_three, u0, z, e1, u1]
        push_cast; ring
      · have h0 : U t (k - j) 2 = 0 := congrFun (pl _ z) 2
        rw [h0]; ring
    · intro j hj
      have h1 : U t j 1 = 0 := by rw [u1, V_off B C hj, mul_zero]
      by_cases z : (k - j) 2 = 0
      · rw [Fin.sum_univ_three, u0, h1, z]
        simp
      · have h0 : U t (k - j) 2 = 0 := congrFun (pl _ z) 2
        rw [h0, mul_zero]
  have lf : lerayField (nonlin (U t)) k = leray k (nonlin (U t) k) := rfl
  rw [lf]
  unfold leray
  by_cases hk : k = 0
  · rw [if_pos hk, hk]; simp
  rw [if_neg hk]
  show nonlin (U t) k 2 - (∑ i, (k i : ℂ) * nonlin (U t) k i) / ((modeSq k : ℝ) : ℂ) * (k 2 : ℂ) = _
  by_cases z : k 2 = 0
  · rw [z, Int.cast_zero, mul_zero, sub_zero]; exact nl
  have zero : nonlin (U t) k = 0 := by
    funext a
    unfold nonlin
    have each : ∀ j : Mode, (∑ i, U t j i * ((k - j) i : ℂ)) * U t (k - j) a = 0 := by
      intro j
      by_cases zj : j 2 = 0
      · have : (k - j) 2 ≠ 0 := by rw [Pi.sub_apply, zj, sub_zero]; exact z
        rw [pl _ this, Pi.zero_apply, mul_zero]
      · rw [pl j zj]; simp
    rw [tsum_congr each, tsum_zero, mul_zero]; rfl
  have z2 : nonlin (U t) k 2 = 0 := congrFun zero 2
  rw [← nl, z2, zero]
  simp

lemma fibre_zero (n : ℤ) (n1 : n ≠ 1) (n2 : n ≠ -1) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (k : Mode) (hk : k 1 = n) :
    U t k 2 = 0 := by
  obtain ⟨M, sM, M0, hM⟩ := major hu (data_tri (c0 B C))
  obtain ⟨w, hw⟩ : ∃ w : ℝ → Mode → ℝ, w = fun x m => if m 1 = n then ‖U x m 2‖ else 0 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℝ, N = fun x => ∑' m, w x m := ⟨_, rfl⟩
  have w0 : ∀ x m, 0 ≤ w x m := fun x m => by rw [hw]; dsimp only; split_ifs <;> positivity
  have wM : ∀ x ∈ Icc (0:ℝ) T, ∀ m, w x m ≤ M m := by
    intro x hx m
    have c := cls_along one_pos hu (data_tri (c0 B C)) hx
    have a1 : ‖U x m 2‖ ≤ em (U x) m := by
      rw [← norm_vE]; exact PiLp.norm_apply_le (vE (U x m)) 2
    have a2 := a1.trans ((em_le_be c.mean m).trans (hM x hx m))
    rw [hw]; dsimp only; split_ifs
    · exact a2
    · exact M0 m
  have sw : ∀ x ∈ Icc (0:ℝ) T, Summable (w x) := fun x hx =>
    Summable.of_nonneg_of_le (w0 x) (wM x hx) sM
  have wc : ∀ m, ContinuousOn (fun x => w x m) (Icc 0 T) := by
    intro m
    rw [hw]; dsimp only
    split_ifs
    · exact (mode_cont hT hu m 2).norm
    · exact continuousOn_const
  have Nc : ContinuousOn N (Icc 0 T) := by
    rw [hN]
    exact continuousOn_tsum wc sM fun m x hx => by
      rw [Real.norm_of_nonneg (w0 x m)]; exact wM x hx m
  have N0 : ∀ x, 0 ≤ N x := fun x => by rw [hN]; exact tsum_nonneg (w0 x)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * π * |(n:ℝ)| * ‖B‖ := ⟨_, rfl⟩
  have c00 : 0 ≤ c := by rw [hc]; positivity

  have one : ∀ m : Mode, m 1 = n → ∀ x ∈ Icc (0:ℝ) T, ‖U x m 2‖ ≤
      ∫ y in (0:ℝ)..x, 2 * π * |(n:ℝ)| * (‖B‖ / 2) * (w y (m - mm (0, true)) + w y (m - mm (0, false))) := by
    intro m hm x hx
    have sub : Icc (0:ℝ) x ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl hx.2
    obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, G = fun y => (2 * π * Complex.I) * (((m 1 : ℤ)) : ℂ)
        * ∑ j ∈ Sx, (heatMult 1 y j : ℂ) * tri (c0 B C) j 1 * U y (m - j) 2 := ⟨_, rfl⟩
    have Gc : ContinuousOn G (Icc 0 T) := by
      rw [hG]
      refine continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => ?_)
      refine ContinuousOn.mul ?_ (mode_cont hT hu (m - j) 2)
      refine (Continuous.mul ?_ continuous_const).continuousOn
      refine Complex.continuous_ofReal.comp ?_
      unfold heatMult; fun_prop
    obtain ⟨E, hE⟩ : ∃ E : ℝ → ℂ, E = fun y => ((Real.exp (waveSq m * y) : ℝ) : ℂ) := ⟨_, rfl⟩
    have Ec : Continuous E := by
      rw [hE]; exact Complex.continuous_ofReal.comp (by fun_prop)
    have d : ∀ y ∈ Ioo (0:ℝ) x, HasDerivAt (fun y => E y * U y m 2) (-(E y * G y)) y := by
      intro y hy
      have yo : y ∈ Ioo (0:ℝ) T := ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩
      have d1 := mode_deriv hu m 2 yo
      have h1 : HasDerivAt (fun y : ℝ => waveSq m * y) (waveSq m) y := by
        simpa only [mul_one] using (hasDerivAt_id' y).const_mul (waveSq m)
      have d2 : HasDerivAt E (((Real.exp (waveSq m * y) * waveSq m : ℝ)) : ℂ) y := by
        rw [hE]; exact h1.exp.ofReal_comp
      refine (d2.mul d1).congr_deriv ?_
      rw [source hT hu (Ioo_subset_Icc_self yo) m, hG, hE]
      simp only [one_mul]
      push_cast; ring
    have ic : ContinuousOn (fun y => E y * U y m 2) (Icc 0 x) :=
      Ec.continuousOn.mul ((mode_cont hT hu m 2).mono sub)
    have ig : IntervalIntegrable (fun y => -(E y * G y)) volume 0 x := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hx.1]
      exact (Ec.continuousOn.mul (Gc.mono sub)).neg
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 ic d ig
    have start : U 0 m 2 = 0 := by
      rw [hu.initial]
      refine w_off B C fun c' => ?_
      unfold Ry at c'
      rw [Finset.mem_insert, Finset.mem_singleton] at c'
      rcases c' with e | e
      · have q : mm (1, true) 1 = 1 := by decide
        rw [e, q] at hm; exact n1 hm.symm
      · have q : mm (1, false) 1 = -1 := by decide
        rw [e, q] at hm; exact n2 hm.symm
    rw [start, mul_zero, sub_zero] at ftc
    have Ex : E x ≠ 0 := by
      rw [hE]; exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have ux : U x m 2 = ∫ y in (0:ℝ)..x, (E x)⁻¹ * -(E y * G y) := by
      rw [intervalIntegral.integral_const_mul, ftc, ← mul_assoc, inv_mul_cancel₀ Ex, one_mul]
    rw [ux]
    have ib : IntervalIntegrable (fun y => 2 * π * |(n:ℝ)| * (‖B‖ / 2)
        * (w y (m - mm (0, true)) + w y (m - mm (0, false)))) volume 0 x := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hx.1]
      exact continuousOn_const.mul (((wc _).mono sub).add ((wc _).mono sub))
    refine intervalIntegral.norm_integral_le_of_norm_le hx.1 (ae_of_all _ fun y hy => ?_) ib
    have y0' : 0 ≤ y := hy.1.le
    have ratio : ‖(E x)⁻¹ * -(E y * G y)‖ ≤ ‖G y‖ := by
      rw [norm_mul, norm_neg, norm_mul, norm_inv, ← mul_assoc]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [hE]
      simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hy.2 ?_)
      exact OpenObligations.Torus.Energy.waveSq_nn m
    refine ratio.trans ?_
    have pq : mm (0, true) ≠ mm (0, false) := by decide
    have s1 : (m - mm (0, true)) 1 = n := by
      have q : mm (0, true) 1 = 0 := by decide
      rw [Pi.sub_apply, q, sub_zero, hm]
    have s2 : (m - mm (0, false)) 1 = n := by
      have q : mm (0, false) 1 = 0 := by decide
      rw [Pi.sub_apply, q, sub_zero, hm]
    have ws1 : w y (m - mm (0, true)) = ‖U y (m - mm (0, true)) 2‖ := by rw [hw]; exact if_pos s1
    have ws2 : w y (m - mm (0, false)) = ‖U y (m - mm (0, false)) 2‖ := by rw [hw]; exact if_pos s2
    have term : ∀ j ∈ Sx, ‖(heatMult 1 y j : ℂ) * tri (c0 B C) j 1 * U y (m - j) 2‖
        ≤ ‖B‖ / 2 * ‖U y (m - j) 2‖ := by
      intro j hj
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm_pos y j).le, V_norm B C hj]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hm_le y0' j)) (norm_nonneg _)
    have pre : ‖(2 * π * Complex.I) * (((m 1 : ℤ)) : ℂ)‖ = 2 * π * |(n:ℝ)| := by
      rw [hm, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
      norm_num
    rw [hG, ws1, ws2]
    dsimp only
    rw [norm_mul, pre, mul_assoc (2 * π * |(n:ℝ)|)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
    refine (Finset.sum_le_sum term).trans_eq ?_
    unfold Sx
    rw [Finset.sum_pair pq, mul_add]
  have shift : ∀ x ∈ Icc (0:ℝ) T, ∀ e : Mode, ∀ F : Finset Mode, ∑ m ∈ F, w x (m - e) ≤ N x := by
    intro x hx e F
    have s' : Summable fun m => w x (m - e) := (sw x hx).comp_injective (Equiv.subRight e).injective
    have t : ∑' m, w x (m - e) = ∑' m, w x m := (Equiv.subRight e).tsum_eq (w x)
    rw [hN]; dsimp only; rw [← t]
    exact s'.sum_le_tsum F fun m _ => w0 x _
  have grow : ∀ x ∈ Icc (0:ℝ) T, N x ≤ c * ∫ y in (0:ℝ)..x, N y := by
    intro x hx
    have sub : Icc (0:ℝ) x ⊆ Icc (0:ℝ) T := Icc_subset_Icc le_rfl hx.2
    have iN : IntervalIntegrable N volume 0 x := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hx.1]; exact Nc.mono sub
    have cN0 : 0 ≤ c * ∫ y in (0:ℝ)..x, N y :=
      mul_nonneg c00 (intervalIntegral.integral_nonneg hx.1 fun y _ => N0 y)
    have fin : ∀ F : Finset Mode, ∑ m ∈ F, w x m ≤ c * ∫ y in (0:ℝ)..x, N y := by
      intro F
      have e : ∑ m ∈ F, w x m = ∑ m ∈ F.filter (fun m => m 1 = n), ‖U x m 2‖ := by
        rw [Finset.sum_filter, hw]
      rw [e]
      have ib : ∀ m : Mode, IntervalIntegrable (fun y => 2 * π * |(n:ℝ)| * (‖B‖ / 2)
          * (w y (m - mm (0, true)) + w y (m - mm (0, false)))) volume 0 x := by
        intro m
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hx.1]
        exact continuousOn_const.mul (((wc _).mono sub).add ((wc _).mono sub))
      refine (Finset.sum_le_sum fun m hm' => one m (Finset.mem_filter.1 hm').2 x hx).trans ?_
      rw [← intervalIntegral.integral_finsetSum fun m _ => ib m, ← intervalIntegral.integral_const_mul]
      have isum : IntervalIntegrable (fun y => ∑ m ∈ F.filter (fun m => m 1 = n), 2 * π * |(n:ℝ)| * (‖B‖ / 2)
          * (w y (m - mm (0, true)) + w y (m - mm (0, false)))) volume 0 x := by
        apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hx.1]
        exact continuousOn_finsetSum _ fun m _ => continuousOn_const.mul (((wc _).mono sub).add ((wc _).mono sub))
      refine intervalIntegral.integral_mono_on hx.1 isum (iN.const_mul c) fun y hy => ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have a1 := shift y (sub hy) (mm (0, true)) (F.filter (fun m => m 1 = n))
      have a2 := shift y (sub hy) (mm (0, false)) (F.filter (fun m => m 1 = n))
      have h := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by positivity : (0:ℝ) ≤ 2 * π * |(n:ℝ)| * (‖B‖ / 2))
      refine h.trans_eq ?_
      rw [hc]; ring
    rw [hN]; dsimp only
    rw [hN] at fin cN0
    exact Real.tsum_le_of_sum_le (w0 x) fin
  have P0 : ∀ x ∈ Icc (0:ℝ) T, ∫ y in (0:ℝ)..x, N y ≤ 0 := by
    have Pc : ContinuousOn (fun x => ∫ y in (0:ℝ)..x, N y) (Icc 0 T) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
        (f := N) (by rw [uIcc_of_le hT]; exact Nc.integrableOn_Icc)
      rwa [uIcc_of_le hT] at this
    have anti : AntitoneOn (fun x => (∫ y in (0:ℝ)..x, N y) * Real.exp (-(c * x))) (Icc 0 T) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (Pc.mul (Continuous.continuousOn (by fun_prop)))
        (f' := fun x => N x * Real.exp (-(c * x)) + (∫ y in (0:ℝ)..x, N y) * (Real.exp (-(c * x)) * -c))
        (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx ⊢
        have hco : ContinuousOn N (Ioo 0 T) := Nc.mono Ioo_subset_Icc_self
        have hi : IntervalIntegrable N volume 0 x := by
          apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hx.1.le]; exact Nc.mono (Icc_subset_Icc_right hx.2.le)
        have d1 := intervalIntegral.integral_hasDerivAt_right hi
          (hco.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hco.continuousAt (isOpen_Ioo.mem_nhds hx))
        have h1 : HasDerivAt (fun x : ℝ => -(c * x)) (-c) x := by
          simpa only [neg_mul, mul_one] using (hasDerivAt_id' x).const_mul (-c)
        exact (d1.mul h1.exp).hasDerivWithinAt
      · rw [interior_Icc] at hx
        have g := grow x (Ioo_subset_Icc_self hx)
        have h := mul_le_mul_of_nonneg_right g (Real.exp_pos (-(c * x))).le
        have r : N x * Real.exp (-(c * x)) + (∫ y in (0:ℝ)..x, N y) * (Real.exp (-(c * x)) * -c)
            = N x * Real.exp (-(c * x)) - c * (∫ y in (0:ℝ)..x, N y) * Real.exp (-(c * x)) := by ring
        linarith
    intro x hx
    have h := anti ⟨le_rfl, hT⟩ hx hx.1
    simp only [intervalIntegral.integral_same, zero_mul] at h
    exact nonpos_of_mul_nonpos_left h (Real.exp_pos _)
  have Nz : N t ≤ 0 := (grow t ht).trans (mul_nonpos_of_nonneg_of_nonpos c00 (P0 t ht))
  have le : w t k ≤ N t := by
    rw [hN]; exact (sw t ht).le_tsum k fun m _ => w0 t m
  have e : w t k = ‖U t k 2‖ := by rw [hw]; exact if_pos hk
  have : ‖U t k 2‖ ≤ 0 := by rw [← e]; exact le.trans Nz
  exact norm_le_zero_iff.1 this

lemma corner_wiener {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    ∑' k, em (U t) k ≤ ‖B‖ * Real.exp (-(4 * π ^ 2 * t)) + Real.sqrt (5 * gradSq (U t) / (3 * π ^ 2)) := by
  obtain ⟨pl, u0, u1⟩ := shape hT hu ht
  have c := cls_along one_pos hu (data_tri (c0 B C)) ht
  have em_le : ∀ k, em (U t) k ≤ ‖U t k 1‖ + ‖U t k 2‖ := by
    intro k
    have e : modeE (U t) k = ‖U t k 1‖ ^ 2 + ‖U t k 2‖ ^ 2 := by
      unfold modeE; rw [Fin.sum_univ_three, u0, norm_zero]; ring
    unfold Jacobs.Geometry.HighSelf.em
    rw [e, Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg (norm_nonneg (U t k 1)) (norm_nonneg (U t k 2))]
  have one1 : ∀ k ∈ Sx, ‖U t k 1‖ = Real.exp (-(4 * π ^ 2 * t)) * (‖B‖ / 2) := by
    intro k hk
    have ms : modeSq k = 1 := by
      unfold Sx at hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> exact modeSq_mm _
    have hh : heatMult 1 t k = Real.exp (-(4 * π ^ 2 * t)) := by
      unfold heatMult waveSq; rw [ms]; congr 1; ring
    rw [u1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hm_pos t k).le, V_norm B C hk, hh]
  have out1 : ∀ k ∉ Sx, ‖U t k 1‖ = 0 := fun k hk => by rw [u1, V_off B C hk, mul_zero, norm_zero]
  have s1 : Summable fun k => ‖U t k 1‖ := summable_of_ne_finset_zero (s := Sx) out1
  have t1 : ∑' k, ‖U t k 1‖ = ‖B‖ * Real.exp (-(4 * π ^ 2 * t)) := by
    have pq : mm (0, true) ≠ mm (0, false) := by decide
    rw [tsum_eq_sum (s := Sx) out1, Finset.sum_congr rfl one1]
    unfold Sx
    rw [Finset.sum_pair pq]; ring
  have le2 : ∀ k, ‖U t k 2‖ ≤ em (U t) k := fun k => by
    rw [← norm_vE]; exact PiLp.norm_apply_le (vE (U t k)) 2
  obtain ⟨M, sM, M0, hM⟩ := major hu (data_tri (c0 B C))
  have sem : Summable (em (U t)) :=
    Summable.of_nonneg_of_le (fun k => Jacobs.Geometry.HighSelf.em_nn _ _)
      (fun k => (em_le_be c.mean k).trans (hM t ht k)) sM
  have s2 : Summable fun k => ‖U t k 2‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) le2 sem
  have g0 : 0 ≤ gradSq (U t) := tsum_nonneg fun k =>
    mul_nonneg (OpenObligations.Torus.Energy.waveSq_nn k) (OpenObligations.Torus.Energy.modeE_nn (U t) k)
  have t2 : ∑' k, ‖U t k 2‖ ≤ Real.sqrt (5 * gradSq (U t) / (3 * π ^ 2)) := by
    refine Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) fun F => ?_
    obtain ⟨F', hF⟩ : ∃ F' : Finset Mode, F' = F.filter (fun k => U t k 2 ≠ 0) := ⟨_, rfl⟩
    have e : ∑ k ∈ F, ‖U t k 2‖ = ∑ k ∈ F', ‖U t k 2‖ := by
      rw [hF, Finset.sum_filter_of_ne]
      intro k _ h c'
      exact h (by rw [c', norm_zero])
    have supp : ∀ k ∈ F', (k 1 = 1 ∨ k 1 = -1) ∧ k 2 = 0 := by
      intro k hk
      rw [hF, Finset.mem_filter] at hk
      refine ⟨?_, ?_⟩
      · by_contra h
        rw [not_or] at h
        exact hk.2 (fibre_zero hT hu (k 1) h.1 h.2 ht k rfl)
      · by_contra h
        exact hk.2 (congrFun (pl k h) 2)
    have ms : ∀ k ∈ F', modeSq k = ((k 0 : ℤ) : ℝ) ^ 2 + 1 := by
      intro k hk
      obtain ⟨h1, h2⟩ := supp k hk
      unfold modeSq
      rw [Fin.sum_univ_three, h2]
      rcases h1 with h1 | h1 <;> rw [h1] <;> push_cast <;> ring
    have mp : ∀ k ∈ F', 0 < modeSq k := fun k hk => by rw [ms k hk]; positivity
    have half : ∀ G : Finset Mode, G ⊆ F' → (∀ k ∈ G, ∀ l ∈ G, k 1 = l 1) →
        ∑ k ∈ G, 1 / (((k 0 : ℤ) : ℝ) ^ 2 + 1) ≤ 10 / 3 := by
      intro G sub same
      have inj : Set.InjOn (fun k : Mode => k 0) G := by
        intro k hk l hl h
        funext i
        have q : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
        rcases q with rfl | rfl | rfl
        · exact h
        · exact same k hk l hl
        · rw [(supp k (sub hk)).2, (supp l (sub hl)).2]
      have im := Finset.sum_image (f := fun m : ℤ => 1 / ((m:ℝ) ^ 2 + 1)) inj
      rw [← im]
      exact (int_inv.1.sum_le_tsum _ fun m _ => by positivity).trans int_inv.2
    have inv : ∑ k ∈ F', 1 / modeSq k ≤ 20 / 3 := by
      have e1 : ∑ k ∈ F', 1 / modeSq k = ∑ k ∈ F', 1 / (((k 0 : ℤ) : ℝ) ^ 2 + 1) :=
        Finset.sum_congr rfl fun k hk => by rw [ms k hk]
      rw [e1, ← Finset.sum_filter_add_sum_filter_not F' (fun k => k 1 = 1)]
      have a1 := half (F'.filter (fun k => k 1 = 1)) (Finset.filter_subset _ _) fun k hk l hl => by
        rw [(Finset.mem_filter.1 hk).2, (Finset.mem_filter.1 hl).2]
      have a2 := half (F'.filter (fun k => ¬ k 1 = 1)) (Finset.filter_subset _ _) fun k hk l hl => by
        obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hk
        obtain ⟨l1, l2⟩ := Finset.mem_filter.1 hl
        rw [(supp k k1).1.resolve_left k2, (supp l l1).1.resolve_left l2]
      linarith
    have grad : ∑ k ∈ F', modeSq k * ‖U t k 2‖ ^ 2 ≤ gradSq (U t) / (4 * π ^ 2) := by
      rw [le_div_iff₀ (by positivity), Finset.sum_mul]
      have s := (Jacobs.Geometry.Agmon.summable_grad (hu.inHs t ht)).sum_le_tsum F' fun k _ =>
        mul_nonneg (OpenObligations.Torus.Energy.waveSq_nn k) (OpenObligations.Torus.Energy.modeE_nn (U t) k)
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) s
      have h : ‖U t k 2‖ ^ 2 ≤ modeE (U t) k := by
        unfold modeE
        exact Finset.single_le_sum (f := fun i => ‖U t k i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 2)
      have w : waveSq k = 4 * π ^ 2 * modeSq k := rfl
      rw [w]
      have m := mul_le_mul_of_nonneg_left h (mul_nonneg (by positivity : (0:ℝ) ≤ 4 * π ^ 2) (show 0 ≤ modeSq k from Finset.sum_nonneg fun _ _ => sq_nonneg _))
      nlinarith
    have cs := Real.sum_mul_le_sqrt_mul_sqrt F' (fun k => Real.sqrt (1 / modeSq k))
      (fun k => Real.sqrt (modeSq k) * ‖U t k 2‖)
    have l : ∑ k ∈ F', Real.sqrt (1 / modeSq k) * (Real.sqrt (modeSq k) * ‖U t k 2‖) = ∑ k ∈ F', ‖U t k 2‖ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have p := mp k hk
      rw [← mul_assoc, ← Real.sqrt_mul (by positivity), one_div_mul_cancel p.ne', Real.sqrt_one, one_mul]
    have r1 : ∑ k ∈ F', Real.sqrt (1 / modeSq k) ^ 2 = ∑ k ∈ F', 1 / modeSq k :=
      Finset.sum_congr rfl fun k hk => Real.sq_sqrt (div_nonneg zero_le_one (mp k hk).le)
    have r2 : ∑ k ∈ F', (Real.sqrt (modeSq k) * ‖U t k 2‖) ^ 2 = ∑ k ∈ F', modeSq k * ‖U t k 2‖ ^ 2 :=
      Finset.sum_congr rfl fun k hk => by rw [mul_pow, Real.sq_sqrt (mp k hk).le]
    rw [l, r1, r2] at cs
    rw [e]
    refine cs.trans ?_
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun k hk => div_nonneg zero_le_one (mp k hk).le)]
    refine Real.sqrt_le_sqrt ?_
    have m := mul_le_mul inv grad (Finset.sum_nonneg fun k hk => mul_nonneg (mp k hk).le (sq_nonneg _))
      (by norm_num)
    refine m.trans_eq ?_
    have : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  have h := sem.tsum_le_tsum em_le (s1.add s2)
  rw [s1.tsum_add s2, t1] at h
  linarith

end corner

theorem corner_unit (B C : ℂ) {h : Field} (H : Data h) {y0 q : ℝ} (q0 : 0 ≤ q) (cq : 385 / 1000 * q < 1)
    (small : y0 * Real.exp ((13 * ‖B‖ ^ 2 + 10 * ‖C‖ ^ 2) / (12 * π ^ 2) / (4 * (1 - 385 / 1000 * q))) < q)
    (hy : Yh h ≤ y0) : ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T (tri (c0 B C) + h) u := by
  have D := data_tri (c0 B C)
  obtain ⟨U, sol, -⟩ := Jacobs.Geometry.Duration.shear_global (corner_shear B C) one_pos
  have hR : ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T (tri (c0 B C)) U := fun T hT => by
    have := sol T hT
    rwa [corner_eq] at this
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, s = fun x => ‖B‖ * Real.exp (-(4 * π ^ 2 * x))
      + Real.sqrt (5 * gradSq (U x) / (3 * π ^ 2)) := ⟨_, rfl⟩
  have gc : ∀ T : ℝ, 0 ≤ T → ContinuousOn (fun x => gradSq (U x)) (Icc 0 T) := fun T hT =>
    Jacobs.Geometry.Discrim.grad_cont one_pos (hR T hT) D
  have g0 : ∀ x, 0 ≤ gradSq (U x) := fun x => tsum_nonneg fun k =>
    mul_nonneg (OpenObligations.Torus.Energy.waveSq_nn k) (OpenObligations.Torus.Energy.modeE_nn (U x) k)
  have sc : ∀ T : ℝ, 0 ≤ T → ContinuousOn s (Icc 0 T) := fun T hT => by
    rw [hs]
    exact (Continuous.continuousOn (by fun_prop)).add (((continuousOn_const.mul (gc T hT)).div_const _).sqrt)
  refine around_global D H hR (s := s) (y0 := y0) (q := q)
    (Is := (13 * ‖B‖ ^ 2 + 10 * ‖C‖ ^ 2) / (12 * π ^ 2)) sc (fun x _ => ?_) (fun x hx => ?_) q0 cq
    (fun T hT => ?_) small hy
  · rw [hs]; dsimp only; positivity
  · rw [hs]; exact corner_wiener hx (hR x hx) ⟨hx, le_rfl⟩
  · have π0 := Real.pi_pos
    have ie : IntervalIntegrable (fun x => Real.exp (-(8 * π ^ 2 * x))) volume 0 T :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have ig : IntervalIntegrable (fun x => gradSq (U x)) volume 0 T := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact gc T hT
    have is : IntervalIntegrable (fun x => s x ^ 2) volume 0 T := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hT]; exact (sc T hT).pow 2
    have pt : ∀ x ∈ Icc (0:ℝ) T, s x ^ 2
        ≤ 2 * ‖B‖ ^ 2 * Real.exp (-(8 * π ^ 2 * x)) + 10 / (3 * π ^ 2) * gradSq (U x) := by
      intro x _
      have q1 : Real.sqrt (5 * gradSq (U x) / (3 * π ^ 2)) ^ 2 = 5 * gradSq (U x) / (3 * π ^ 2) :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (g0 x)) (by positivity))
      have q2 : (‖B‖ * Real.exp (-(4 * π ^ 2 * x))) ^ 2 = ‖B‖ ^ 2 * Real.exp (-(8 * π ^ 2 * x)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      have q3 : 10 / (3 * π ^ 2) * gradSq (U x) = 2 * (5 * gradSq (U x) / (3 * π ^ 2)) := by ring
      rw [hs]; dsimp only
      nlinarith [sq_nonneg (‖B‖ * Real.exp (-(4 * π ^ 2 * x)) - Real.sqrt (5 * gradSq (U x) / (3 * π ^ 2)))]
    have mono := intervalIntegral.integral_mono_on hT is ((ie.const_mul _).add (ig.const_mul _)) pt
    rw [intervalIntegral.integral_add (ie.const_mul _) (ig.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at mono
    have eint : ∫ x in (0:ℝ)..T, Real.exp (-(8 * π ^ 2 * x)) ≤ 1 / (8 * π ^ 2) := by
      have d : ∀ x ∈ uIcc (0:ℝ) T, HasDerivAt (fun x => -Real.exp (-(8 * π ^ 2 * x)) / (8 * π ^ 2))
          (Real.exp (-(8 * π ^ 2 * x))) x := by
        intro x _
        have h1 : HasDerivAt (fun x : ℝ => -(8 * π ^ 2 * x)) (-(8 * π ^ 2)) x := by
          simpa only [neg_mul, mul_one] using (hasDerivAt_id' x).const_mul (-(8 * π ^ 2))
        refine (h1.exp.neg.div_const (8 * π ^ 2)).congr_deriv ?_
        have : (8:ℝ) * π ^ 2 ≠ 0 := by positivity
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d ie]
      rw [mul_zero, neg_zero, Real.exp_zero, ← sub_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := Real.exp_pos (-(8 * π ^ 2 * T))
      linarith
    have gint : ∫ x in (0:ℝ)..T, gradSq (U x) ≤ (‖B‖ ^ 2 + ‖C‖ ^ 2) / 4 := by
      have e := Jacobs.Geometry.Selection.grad_integral D (hR T hT) (t := T) ⟨hT, le_rfl⟩
      have p : 0 ≤ Jacobs.Geometry.Transfer.total (U T) :=
        tsum_nonneg fun k => OpenObligations.Torus.Energy.modeE_nn _ _
      have tt : Jacobs.Geometry.Transfer.total (tri (c0 B C)) = (‖B‖ ^ 2 + ‖C‖ ^ 2) / 2 := by
        rw [total_tri]
        have e0 : c0 B C 0 = 0 := rfl
        have e1 : c0 B C 1 = B := rfl
        have e2 : c0 B C 2 = C := rfl
        rw [e0, e1, e2, norm_zero]; ring
      linarith
    have m1 := mul_le_mul_of_nonneg_left eint (by positivity : (0:ℝ) ≤ 2 * ‖B‖ ^ 2)
    have m2 := mul_le_mul_of_nonneg_left gint (by positivity : (0:ℝ) ≤ 10 / (3 * π ^ 2))
    have id : 2 * ‖B‖ ^ 2 * (1 / (8 * π ^ 2)) + 10 / (3 * π ^ 2) * ((‖B‖ ^ 2 + ‖C‖ ^ 2) / 4)
        = (13 * ‖B‖ ^ 2 + 10 * ‖C‖ ^ 2) / (12 * π ^ 2) := by
      have : π ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    linarith

lemma fscale_tri (r : ℝ) (c : Fin 3 → ℂ) : fscale r (tri c) = tri (fun a => (r : ℂ) * c a) := by
  funext k a
  unfold OpenObligations.Torus.Scaling.fscale tri
  split_ifs
  · ring
  · rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
  · rw [mul_zero]

theorem corner_global {ν : ℝ} (hν : 0 < ν) (B C : ℂ) {h : Field} (H : Data h)
    (hy : Yh h ≤ ν * (9 / 10 * Real.exp (-((13 * ‖B‖ ^ 2 + 10 * ‖C‖ ^ 2) / (12 * π ^ 2 * ν ^ 2) / (123 / 50))))) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T (tri (c0 B C) + h) u := by
  refine lift_viscosity hν ?_
  have νi : 0 < ν⁻¹ := inv_pos.2 hν
  have split : fscale ν⁻¹ (tri (c0 B C) + h) = tri (c0 (((ν⁻¹ : ℝ) : ℂ) * B) (((ν⁻¹ : ℝ) : ℂ) * C))
      + fscale ν⁻¹ h := by
    have e : (fun a => (((ν⁻¹ : ℝ)) : ℂ) * c0 B C a) = c0 (((ν⁻¹ : ℝ) : ℂ) * B) (((ν⁻¹ : ℝ) : ℂ) * C) := by
      funext a
      have q : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
      rcases q with rfl | rfl | rfl
      · show (((ν⁻¹ : ℝ)) : ℂ) * 0 = 0
        rw [mul_zero]
      · rfl
      · rfl
    rw [← e, ← fscale_tri]
    funext k i
    unfold OpenObligations.Torus.Scaling.fscale
    simp only [Pi.add_apply, mul_add]
  rw [split]
  have nB : ‖((ν⁻¹ : ℝ) : ℂ) * B‖ = ‖B‖ / ν := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg νi.le, inv_mul_eq_div]
  have nC : ‖((ν⁻¹ : ℝ) : ℂ) * C‖ = ‖C‖ / ν := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg νi.le, inv_mul_eq_div]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (13 * ‖B‖ ^ 2 + 10 * ‖C‖ ^ 2) / (12 * π ^ 2 * ν ^ 2) / (123 / 50) := ⟨_, rfl⟩
  rw [← hE] at hy
  refine corner_unit _ _ (data_scale ν⁻¹ H) (y0 := 9 / 10 * Real.exp (-E)) (q := 1) zero_le_one (by norm_num)
    ?_ (by rw [Yh_scale, abs_of_pos νi, inv_mul_le_iff₀ hν]; exact hy)
  have ee : (13 * ‖((ν⁻¹ : ℝ) : ℂ) * B‖ ^ 2 + 10 * ‖((ν⁻¹ : ℝ) : ℂ) * C‖ ^ 2) / (12 * π ^ 2)
      / (4 * (1 - 385 / 1000 * 1)) = E := by
    rw [nB, nC, hE]
    have : π ≠ 0 := Real.pi_ne_zero
    have : ν ≠ 0 := hν.ne'
    field_simp
    ring
  rw [ee, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  norm_num

theorem corner_solTorus {ν : ℝ} (hν : 0 < ν) (B C : ℂ) {h : Field} (H : Data h)
    (hy : Yh h ≤ ν * (9 / 10 * Real.exp (-((13 * ‖B‖ ^ 2 + 10 * ‖C‖ ^ 2) / (12 * π ^ 2 * ν ^ 2) / (123 / 50))))) :
    Clay.NavierStokes.SolTorus ν (synth (tri (c0 B C) + h)) Clay.NavierStokes.zeroForce :=
  Jacobs.Geometry.Middle.solTorus_synth_of_global hν (data_sum (data_tri _) H) (corner_global hν B C H hy)

def tau : Mode ≃ Mode where
  toFun k j := k (j + 2)
  invFun k j := k (j + 1)
  left_inv k := by
    funext j
    have q : ∀ j : Fin 3, j + 1 + 2 = j := by decide
    show k (j + 1 + 2) = k j
    rw [q]
  right_inv k := by
    funext j
    have q : ∀ j : Fin 3, j + 2 + 1 = j := by decide
    show k (j + 2 + 1) = k j
    rw [q]

def rot (f : Field) : Field := fun k a => f (tau k) (a + 1)

lemma tau_next (k : Mode) (i : Fin 3) : tau k (i + 1) = k i := by
  have q : ∀ i : Fin 3, i + 1 + 2 = i := by decide
  show k (i + 1 + 2) = k i
  rw [q]

lemma sum_next (g : Fin 3 → ℂ) : ∑ i, g (i + 1) = ∑ i, g i := Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) g
lemma sum_next_r (g : Fin 3 → ℝ) : ∑ i, g (i + 1) = ∑ i, g i := Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) g

lemma modeSq_tau (k : Mode) : modeSq (tau k) = modeSq k := by
  unfold modeSq
  rw [← sum_next_r (fun i => ((tau k i : ℤ) : ℝ) ^ 2)]
  exact Finset.sum_congr rfl fun i _ => by rw [tau_next]

lemma dot_tau (k : Mode) (v : Fin 3 → ℂ) : ∑ i, (k i : ℂ) * v (i + 1) = ∑ i, (tau k i : ℂ) * v i := by
  rw [← sum_next (fun i => (tau k i : ℂ) * v i)]
  exact Finset.sum_congr rfl fun i _ => by rw [tau_next]

lemma nonlin_rot (f : Field) : nonlin (rot f) = rot (nonlin f) := by
  funext k a
  show (2 * π * Complex.I) * ∑' j : Mode, (∑ i, rot f j i * ((k - j) i : ℂ)) * rot f (k - j) a
    = (2 * π * Complex.I) * ∑' j : Mode, (∑ i, f j i * ((tau k - j) i : ℂ)) * f (tau k - j) (a + 1)
  congr 1
  rw [← tau.tsum_eq (fun j => (∑ i, f j i * ((tau k - j) i : ℂ)) * f (tau k - j) (a + 1))]
  refine tsum_congr fun j => ?_
  have sub : tau k - tau j = tau (k - j) := rfl
  rw [sub]
  congr 1
  have h := dot_tau (k - j) (fun i => f (tau j) i)
  refine Eq.trans ?_ (Eq.trans h ?_)
  · exact Finset.sum_congr rfl fun i _ => by unfold rot; ring
  · exact Finset.sum_congr rfl fun i _ => by ring

lemma leray_rot (f : Field) : lerayField (rot f) = rot (lerayField f) := by
  funext k a
  show leray k (rot f k) a = leray (tau k) (f (tau k)) (a + 1)
  unfold leray
  have z : tau k = 0 ↔ k = 0 := by
    constructor
    · intro h
      exact tau.injective (by rw [h]; rfl)
    · intro h; rw [h]; rfl
  by_cases hk : k = 0
  · rw [if_pos hk, if_pos (z.2 hk)]; rfl
  rw [if_neg hk, if_neg (fun c => hk (z.1 c))]
  show rot f k a - (∑ i, (k i : ℂ) * rot f k i) / ((modeSq k : ℝ) : ℂ) * (k a : ℂ)
    = f (tau k) (a + 1) - (∑ i, (tau k i : ℂ) * f (tau k) i) / ((modeSq (tau k) : ℝ) : ℂ) * (tau k (a + 1) : ℂ)
  rw [modeSq_tau, tau_next, ← dot_tau k (fun i => f (tau k) i)]
  rfl

lemma weight_tau (s : ℝ) (k : Mode) : weight s (tau k) = weight s k := by unfold weight; rw [modeSq_tau]

lemma hsNormSq_rot (s : ℝ) (f : Field) : hsNormSq s (rot f) = hsNormSq s f := by
  unfold hsNormSq
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) (fun i => hsNormSqS s fun k => f k i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold hsNormSqS
  rw [← tau.tsum_eq (fun k => weight s k ^ 2 * ‖f k (Equiv.addRight (1 : Fin 3) i)‖ ^ 2)]
  exact tsum_congr fun k => by rw [weight_tau]; rfl

lemma inHs_rot {s : ℝ} {f : Field} (h : InHs s f) : InHs s (rot f) := fun i => by
  have e := (tau.summable_iff).2 (h (i + 1))
  refine e.congr fun k => ?_
  show weight s (tau k) ^ 2 * ‖f (tau k) (i + 1)‖ ^ 2 = weight s k ^ 2 * ‖rot f k i‖ ^ 2
  rw [weight_tau]; rfl

def Lc : Vec ≃L[ℂ] Vec := (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.addRight (1 : Fin 3))).toContinuousLinearEquiv

lemma Lc_apply (v : Vec) (a : Fin 3) : Lc v a = v (a + 1) := rfl

lemma integral_Lc (F : ℝ → Vec) (t : ℝ) : ∫ x in (0:ℝ)..t, Lc (F x) = Lc (∫ x in (0:ℝ)..t, F x) := by
  unfold intervalIntegral
  rw [Lc.integral_comp_comm, Lc.integral_comp_comm, map_sub]

lemma mild_rot {ν T : ℝ} {u₀ : Field} {u : ℝ → Field} (hu : MildSolution 2 ν T u₀ u) :
    MildSolution 2 ν T (rot u₀) (fun t => rot (u t)) where
  initial := by rw [hu.initial]
  inHs t ht := inHs_rot (hu.inHs t ht)
  continuous t ht ε hε := by
    obtain ⟨δ, δ0, hδ⟩ := hu.continuous t ht ε hε
    refine ⟨δ, δ0, fun t' ht' d => ?_⟩
    have e : rot (u t') - rot (u t) = rot (u t' - u t) := rfl
    rw [e, hsNormSq_rot]
    exact hδ t' ht' d
  duhamel t ht k := by
    have h := hu.duhamel t ht (tau k)
    have hm : ∀ x : ℝ, heatMult ν x (tau k) = heatMult ν x k := fun x => by
      unfold heatMult waveSq; rw [modeSq_tau]
    have e : (fun τ => ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (rot (u τ)))) k a) : Vec))
        = fun τ => Lc (fun a => (heatMult ν (t - τ) (tau k) : ℂ) * (lerayField (nonlin (u τ))) (tau k) a) := by
      funext τ a
      rw [Lc_apply, nonlin_rot, leray_rot, hm]
      rfl
    rw [e, integral_Lc]
    have l : rot (u t) k = Lc (u t (tau k)) := rfl
    rw [l, h, map_sub]
    congr 1
    funext a
    rw [Lc_apply, hm]
    rfl

lemma data_rot {f : Field} (D : Data f) : Data (rot f) where
  smooth r i := (inHs_rot (D.smooth r)) i
  div k := by
    show ∑ i, (k i : ℂ) * f (tau k) (i + 1) = 0
    rw [dot_tau k (fun i => f (tau k) i)]
    exact D.div (tau k)
  real k i := by
    show f (tau (-k)) (i + 1) = star (f (tau k) (i + 1))
    have e : tau (-k) = -tau k := rfl
    rw [e]; exact D.real (tau k) (i + 1)
  mean := by
    funext i
    show f (tau 0) (i + 1) = 0
    have e : tau 0 = 0 := rfl
    rw [e, D.mean]; rfl

lemma Yh_rot (f : Field) : Yh (rot f) = Yh f := by
  unfold Yh
  rw [← tau.tsum_eq (fun k => em f k / rho k)]
  refine tsum_congr fun k => ?_
  have e1 : em (rot f) k = em f (tau k) := by
    have m : modeE (rot f) k = modeE f (tau k) := by
      unfold modeE
      exact sum_next_r (fun i => ‖f (tau k) i‖ ^ 2)
    unfold Jacobs.Geometry.HighSelf.em
    rw [m]
  have e2 : rho (tau k) = rho k := by
    rw [Jacobs.Geometry.HighSelf.rho_eq, Jacobs.Geometry.HighSelf.rho_eq, modeSq_tau]
  rw [e1, e2]

lemma rot_tri (c : Fin 3 → ℂ) : rot (tri c) = tri (fun a => c (a + 1)) := by
  funext k a
  have key' : ∀ b : Bool, tau k = mm (a + 1 + 2, b) ↔ k = mm (a + 2, b) := by
    intro b
    have e : mm (a + 1 + 2, b) = tau (mm (a + 2, b)) := by
      have q : ∀ (a : Fin 3) (b : Bool), mm (a + 1 + 2, b) = fun j => mm (a + 2, b) (j + 2) := by decide
      exact q a b
    rw [e]; exact tau.injective.eq_iff
  show tri c (tau k) (a + 1) = tri (fun a => c (a + 1)) k a
  unfold tri
  simp only [key']

lemma rot3 (f : Field) : rot (rot (rot f)) = f := by
  funext k a
  show f (tau (tau (tau k))) (a + 1 + 1 + 1) = f k a
  have e : tau (tau (tau k)) = k := by
    funext j
    have q : ∀ j : Fin 3, j + 2 + 2 + 2 = j := by decide
    show k (j + 2 + 2 + 2) = k j
    rw [q]
  have q : ∀ a : Fin 3, a + 1 + 1 + 1 = a := by decide
  rw [e, q]

theorem corner_xy_solTorus {ν : ℝ} (hν : 0 < ν) (B C : ℂ) {h : Field} (H : Data h)
    (hy : Yh h ≤ ν * (9 / 10 * Real.exp (-((13 * ‖B‖ ^ 2 + 10 * ‖C‖ ^ 2) / (12 * π ^ 2 * ν ^ 2) / (123 / 50))))) :
    Clay.NavierStokes.SolTorus ν (synth (tri ![B, C, 0] + h)) Clay.NavierStokes.zeroForce := by
  have e0 : (fun a => c0 B C (a + 1)) = ![B, C, 0] := by
    funext a
    have q : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
    rcases q with rfl | rfl | rfl <;> rfl
  have H' : Data (rot (rot h)) := data_rot (data_rot H)
  have hy' : Yh (rot (rot h)) ≤ ν * (9 / 10 * Real.exp (-((13 * ‖B‖ ^ 2 + 10 * ‖C‖ ^ 2)
      / (12 * π ^ 2 * ν ^ 2) / (123 / 50)))) := by rw [Yh_rot, Yh_rot]; exact hy
  obtain ⟨u, hu⟩ := corner_global hν B C H' hy'
  have dat : rot (tri (c0 B C) + rot (rot h)) = tri ![B, C, 0] + h := by
    have a1 : rot (tri (c0 B C) + rot (rot h)) = rot (tri (c0 B C)) + rot (rot (rot h)) := rfl
    rw [a1, rot3, rot_tri, e0]
  refine Jacobs.Geometry.Middle.solTorus_synth_of_global hν (data_sum (data_tri _) H)
    ⟨fun t => rot (u t), fun T hT => ?_⟩
  have m := mild_rot (hu T hT)
  rwa [dat] at m

end Jacobs.Geometry.Reference

#print axioms Jacobs.Geometry.Reference.around_global
#print axioms Jacobs.Geometry.Reference.fibre_zero
#print axioms Jacobs.Geometry.Reference.corner_solTorus
#print axioms Jacobs.Geometry.Reference.corner_xy_solTorus
