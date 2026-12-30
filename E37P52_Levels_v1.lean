import E37P39_Least_v2

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation
open Jacobs.Geometry.Converse
open scoped BigOperators Real

namespace Jacobs.Geometry.Levels

lemma weight_one_sq (k : Mode) : weight 1 k ^ 2 = 1 + modeSq k := by
  have m : 0 ≤ modeSq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h0 : (0:ℝ) ≤ 1 + modeSq k := by linarith
  unfold weight
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

lemma h1_split {f : Field} (h : InHs 1 f) :
    hsNormSq 1 f = total f + gradSq f / (4 * π ^ 2) := by
  have m0 : ∀ k : Mode, 0 ≤ modeSq k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e0 : ∀ k, 0 ≤ modeE f k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi : ∀ i, Summable fun k => weight 1 k ^ 2 * ‖f k i‖ ^ 2 := fun i => h i
  have hw : Summable fun k => (1 + modeSq k) * modeE f k := by
    refine (summable_sum (s := Finset.univ) fun i _ => hi i).congr fun k => ?_
    simp only [weight_one_sq]
    unfold modeE
    rw [Finset.mul_sum]
  have he : Summable fun k => modeE f k :=
    Summable.of_nonneg_of_le e0 (fun k => by nlinarith [e0 k, m0 k]) hw
  have hs : Summable fun k => modeSq k * modeE f k := (hw.sub he).congr fun k => by ring
  have e1 : hsNormSq 1 f = ∑' k, (1 + modeSq k) * modeE f k := by
    have sw : ∑' k, ∑ i, weight 1 k ^ 2 * ‖f k i‖ ^ 2
        = ∑ i, ∑' k, weight 1 k ^ 2 * ‖f k i‖ ^ 2 := Summable.tsum_finsetSum fun i _ => hi i
    show ∑ i, ∑' k, weight 1 k ^ 2 * ‖f k i‖ ^ 2 = _
    rw [← sw]
    refine tsum_congr fun k => ?_
    simp only [weight_one_sq]
    unfold modeE
    rw [Finset.mul_sum]
  have e2 : gradSq f / (4 * π ^ 2) = ∑' k, modeSq k * modeE f k := by
    unfold gradSq
    rw [div_eq_iff (by positivity), ← tsum_mul_right]
    exact tsum_congr fun k => by unfold waveSq; ring
  rw [e1, e2]
  unfold total
  rw [← he.tsum_add hs]
  exact tsum_congr fun k => by ring

theorem h1_bound {u₀ : Field} {u : ℝ → Field} {T θ A : ℝ} (hD : Data u₀) (hT : 0 ≤ T)
    (hu : MildSolution 2 1 T u₀ u) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hA : hsNorm 1 u₀ ≤ A) (hθA : A ^ 4 ≤ θ ^ 4 * (512 / 3)) :
    hsNorm 1 (u T) ≤ hsNorm 1 u₀ * Real.sqrt (Jacobs.Geometry.Centred.Gb θ) := by
  have tl : total (u T) ≤ total u₀ := by
    have en := energy_along one_pos hu hD ⟨hT, le_rfl⟩
    have nn : 0 ≤ ∫ τ in (0:ℝ)..T, gradSq (u τ) :=
      intervalIntegral.integral_nonneg hT fun _ _ => gradSq_nn _
    linarith
  rcases lt_or_eq_of_le (Jacobs.Geometry.Endpoint.total_nonneg' u₀) with pos | zero
  swap
  · have z : total (u T) = 0 :=
      le_antisymm (by linarith) (Jacobs.Geometry.Endpoint.total_nonneg' (u T))
    have w : u T = 0 := Jacobs.Geometry.Least.eq_zero_of_total (hu.inHs T ⟨hT, le_rfl⟩) z
    have l : hsNorm 1 (u T) = 0 := by
      rw [w]; unfold hsNorm hsNormSq hsNormSqS; simp
    rw [l]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have e0 := h1_split (hD.smooth 1)
  have eT := h1_split
    (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hu.inHs T ⟨hT, le_rfl⟩) : InHs 1 (u T))
  have n0 : 0 ≤ hsNormSq 1 u₀ := by
    rw [e0]
    exact add_nonneg pos.le (div_nonneg (gradSq_nn _) (by positivity))
  have prod : total u₀ * gradSq u₀ ≤ θ ^ 4 * Jacobs.Geometry.Centred.P1 1 := by
    unfold Jacobs.Geometry.Centred.P1
    have hx : hsNormSq 1 u₀ ≤ A ^ 2 := (Real.sqrt_le_iff.1 hA).2
    have hx2 : (hsNormSq 1 u₀) ^ 2 ≤ A ^ 4 :=
      (pow_le_pow_left₀ n0 hx 2).trans_eq (by ring)
    have p2 : (0:ℝ) < π ^ 2 := by positivity
    have h4 : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = gradSq u₀ / (4 * π ^ 2) := ⟨_, rfl⟩
    have G : gradSq u₀ = 4 * π ^ 2 * g := by rw [hg, mul_div_cancel₀ _ h4]
    have am : 4 * (total u₀ * g) ≤ (hsNormSq 1 u₀) ^ 2 := by
      rw [e0, ← hg]; nlinarith [sq_nonneg (total u₀ - g)]
    calc total u₀ * gradSq u₀ = π ^ 2 * (4 * (total u₀ * g)) := by rw [G]; ring
      _ ≤ π ^ 2 * (θ ^ 4 * (512 / 3)) :=
        mul_le_mul_of_nonneg_left (am.trans (hx2.trans hθA)) p2.le
      _ = θ ^ 4 * (512 / 3 * π ^ 2 * 1 ^ 4) := by ring
  have h0u : u 0 = u₀ := hu.initial
  have gb := Jacobs.Geometry.Centred.grad_bound one_pos hu hD pos hT (a := 0) (θ := θ)
    ⟨le_rfl, hT⟩ hθ hθ1 (by rw [h0u]; exact prod) T ⟨hT, le_rfl⟩
  rw [h0u] at gb
  have hb : hsNormSq 1 (u T) ≤ hsNormSq 1 u₀ * Jacobs.Geometry.Centred.Gb θ := by
    rw [eT, e0]
    have g1 := Jacobs.Geometry.Centred.one_le_Gb θ
    have te : total (u T) ≤ total u₀ * Jacobs.Geometry.Centred.Gb θ :=
      tl.trans (le_mul_of_one_le_right pos.le g1)
    have gg : gradSq (u T) / (4 * π ^ 2)
        ≤ gradSq u₀ / (4 * π ^ 2) * Jacobs.Geometry.Centred.Gb θ := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right gb (by positivity)
    rw [add_mul]; exact add_le_add te gg
  unfold hsNorm
  rw [← Real.sqrt_mul n0]
  exact Real.sqrt_le_sqrt hb

theorem h1_nine_fifths {u₀ : Field} {u : ℝ → Field} {T : ℝ} (hD : Data u₀) (hT : 0 ≤ T)
    (hu : MildSolution 2 1 T u₀ u) (hA : hsNorm 1 u₀ ≤ 9 / 5) :
    hsNorm 1 (u T) ≤ hsNorm 1 u₀ := by
  have h := h1_bound hD hT hu (θ := 1 / 2) (by norm_num) (by norm_num) hA (by norm_num)
  have g : Jacobs.Geometry.Centred.Gb (1 / 2) = 1 := by
    norm_num [Jacobs.Geometry.Centred.Gb]
  rwa [g, Real.sqrt_one, mul_one] at h

theorem h1_three {u₀ : Field} {u : ℝ → Field} {T : ℝ} (hD : Data u₀) (hT : 0 ≤ T)
    (hu : MildSolution 2 1 T u₀ u) (hA : hsNorm 1 u₀ ≤ 3) :
    hsNorm 1 (u T) ≤ 15625 / 243 := by
  have h := h1_bound hD hT hu (θ := 5 / 6) (by norm_num) (by norm_num) hA (by norm_num)
  have g : Jacobs.Geometry.Centred.Gb (5 / 6) = (15625 / 729) ^ 2 := by
    unfold Jacobs.Geometry.Centred.Gb
    have x : (1:ℝ) / (2 * (1 - 5 / 6)) = ((3:ℕ):ℝ) := by norm_num
    rw [x, Real.rpow_natCast, max_eq_right (by norm_num)]
    norm_num
  rw [g, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 15625 / 729)] at h
  calc hsNorm 1 (u T) ≤ hsNorm 1 u₀ * (15625 / 729) := h
    _ ≤ 3 * (15625 / 729) := mul_le_mul_of_nonneg_right hA (by norm_num)
    _ = 15625 / 243 := by norm_num

theorem singular_h1_floor {a : Field} (D : Data a) (ha : Jacobs.Geometry.Least.Singular a) :
    512 / 3 < (hsNormSq 1 a) ^ 2 := by
  obtain ⟨Tstar, u, hmax⟩ :=
    OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos a ha.1.h2 ha.1.div
  have htop : Tstar ≠ ⊤ := fun h =>
    ha.2 ⟨u, fun T hT => hmax.mild T hT (h ▸ ENNReal.ofReal_lt_top)⟩
  have T0 : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  have p := Jacobs.Geometry.Centred.product_floor D (Jacobs.Geometry.Least.total_pos ha)
    hmax htop le_rfl T0
  have h0 : u 0 = a := (hmax.mild 0 le_rfl (by simpa using hmax.pos)).initial
  rw [h0] at p
  unfold Jacobs.Geometry.Centred.P1 at p
  have e0 := h1_split (D.smooth 1)
  have p2 : (0:ℝ) < π ^ 2 := by positivity
  have h4 : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = gradSq a / (4 * π ^ 2) := ⟨_, rfl⟩
  have G : gradSq a = 4 * π ^ 2 * g := by rw [hg, mul_div_cancel₀ _ h4]
  have am : 4 * (total a * g) ≤ (hsNormSq 1 a) ^ 2 := by
    rw [e0, ← hg]; nlinarith [sq_nonneg (total a - g)]
  have key : π ^ 2 * (512 / 3) < π ^ 2 * (hsNormSq 1 a) ^ 2 := by
    calc π ^ 2 * (512 / 3) = 512 / 3 * π ^ 2 * 1 ^ 4 := by ring
      _ < total a * gradSq a := p
      _ = π ^ 2 * (4 * (total a * g)) := by rw [G]; ring
      _ ≤ π ^ 2 * (hsNormSq 1 a) ^ 2 := mul_le_mul_of_nonneg_left am p2.le
  exact lt_of_mul_lt_mul_left key p2.le

theorem second_order_of_modes {b : ℕ → Field} {a : Field} {c : ℕ → ℝ} {C : ℝ}
    (lim : ∀ k i, Tendsto (fun n => b n k i) atTop (𝓝 (a k i)))
    (bound : ∀ n (F : Finset Mode), ∑ k ∈ F, waveSq k ^ 2 * modeE (b n) k ≤ c n)
    (hc : Tendsto c atTop (𝓝 C)) :
    Summable (fun k => waveSq k ^ 2 * modeE a k) ∧ lapSq a ≤ C := by
  have nn : ∀ k, 0 ≤ waveSq k ^ 2 * modeE a k := fun k =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have fin : ∀ F : Finset Mode, ∑ k ∈ F, waveSq k ^ 2 * modeE a k ≤ C := by
    intro F
    have t : Tendsto (fun n => ∑ k ∈ F, waveSq k ^ 2 * modeE (b n) k) atTop
        (𝓝 (∑ k ∈ F, waveSq k ^ 2 * modeE a k)) :=
      tendsto_finset_sum _ fun k _ =>
        (tendsto_finset_sum _ fun i _ => ((lim k i).norm.pow 2)).const_mul _
    exact le_of_tendsto_of_tendsto' t hc fun n => bound n F
  have s := summable_of_sum_le nn fin
  exact ⟨s, s.tsum_le_of_sum_le fin⟩

end Jacobs.Geometry.Levels

#print axioms Jacobs.Geometry.Levels.h1_bound
#print axioms Jacobs.Geometry.Levels.h1_nine_fifths
#print axioms Jacobs.Geometry.Levels.h1_three
#print axioms Jacobs.Geometry.Levels.singular_h1_floor
#print axioms Jacobs.Geometry.Levels.second_order_of_modes
