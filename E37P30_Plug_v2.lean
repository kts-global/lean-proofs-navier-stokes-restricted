import E37P30_Strain_v3
import E37P30_Remaining_v1

set_option autoImplicit false

open MeasureTheory Set
open OpenObligations.Torus OpenObligations.Torus.Energy OpenObligations.Torus.NC
open scoped BigOperators Real
open Jacobs.Geometry.Strain (barrier)
open OpenObligations.Torus.Fidelity

namespace Jacobs.Geometry.Continuation

open E37P22

lemma gradSq_continuousOn {ν T : ℝ} (hν : 0 < ν) (hT : 0 ≤ T) {a : Field} {u : ℝ → Field}
    (hs : ∀ r, InHs r a) (hu : MildSolution 2 ν T a u) : ContinuousOn (fun s => gradSq (u s)) (Icc 0 T) := by
  have hD : ∀ n, E35P3R.DiffN T n u := fun n => E35P3S.diffN_u ν T hν hT a hs u hu n
  have hreg : E35P3R.Reg T u := E35P3R.DiffN.reg T 0 (hD 0)
  obtain ⟨C1, C10, hb1⟩ := reg_bnd hreg 1
  have e : ∀ s, gradSq (u s) = ∑' k, waveSq k * modeE (u s) k := fun s => rfl
  simp_rw [e]
  refine continuousOn_tsum (u := fun k => C1 * C1 * w4 k) (fun k => ?_) (summable_w4.mul_left _)
    (fun k s hs' => ?_)
  · exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => ((hreg.2 k i).norm.pow 2))
  · have hE0 : 0 ≤ modeE (u s) k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (E37P22.waveSq_nn k) hE0)]
    have h1 : modeE (u s) k ≤ Af (u s) k ^ 2 := by
      unfold modeE Af
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      nlinarith [mul_nonneg (norm_nonneg (u s k 0)) (norm_nonneg (u s k 1)),
        mul_nonneg (norm_nonneg (u s k 1)) (norm_nonneg (u s k 2)),
        mul_nonneg (norm_nonneg (u s k 0)) (norm_nonneg (u s k 2))]
    have h2 := hb1 s hs' k
    rw [pow_one] at h2
    have h3 := pow_le_pow_left₀ (mul_nonneg (kap_nn k) (Af_nn _ _)) h2 2
    have h4 : w4 k ^ 2 ≤ w4 k := by
      rw [pow_two]
      exact mul_le_of_le_one_right (w4_nn k) (w4_le_one k)
    calc waveSq k * modeE (u s) k ≤ waveSq k * Af (u s) k ^ 2 := mul_le_mul_of_nonneg_left h1 (E37P22.waveSq_nn k)
      _ = (kap k * Af (u s) k) ^ 2 := by rw [mul_pow, kap_sq]
      _ ≤ (C1 * w4 k) ^ 2 := h3
      _ = C1 * C1 * w4 k ^ 2 := by ring
      _ ≤ C1 * C1 * w4 k := mul_le_mul_of_nonneg_left h4 (mul_nonneg C10 C10)

theorem region_of_stretching {ν c : ℝ} (hν : 0 < ν) (hc : 0 ≤ c) {u₀ : Field} (hs : ∀ r, InHs r u₀)
    (hd : DivFree u₀) (hr : IsRealField u₀) (hsmall : c * (hsNormSq 0 u₀ * gradSq u₀) < ν ^ 4)
    (hbound : ∀ T : ℝ, 0 ≤ T → ∀ u : ℝ → Field, MildSolution 2 ν T u₀ u → ∀ s ∈ Icc 0 T,
      stretching (u s) ≤ ν * lapSq (u s) + c * gradSq (u s) ^ 3 / ν ^ 3) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u := by
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 ν (by norm_num) hν u₀ (hs 2) hd
  by_cases htop : Tstar = ⊤
  · exact ⟨u, fun T hT => hmax.mild T hT (by rw [htop]; exact ENNReal.ofReal_lt_top)⟩
  exfalso
  have G0nn : ∀ f : Field, 0 ≤ gradSq f := fun f => tsum_nonneg fun k =>
    mul_nonneg (E37P22.waveSq_nn k) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set e0 := hsNormSq 0 u₀ with he0
  set G0 := gradSq u₀ with hG0
  have e00 : 0 ≤ e0 := hsNormSq_nn 0 u₀
  have G00 : 0 ≤ G0 := G0nn u₀
  have ce : 0 ≤ c * e0 := mul_nonneg hc e00
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ c * e0 * (G0 + ε) < ν ^ 4 := by
    have gap : 0 < ν ^ 4 - c * (e0 * G0) := by linarith
    refine ⟨(ν ^ 4 - c * (e0 * G0)) / (2 * (c * e0 + 1)), by positivity, ?_⟩
    have h1 : c * e0 * ((ν ^ 4 - c * (e0 * G0)) / (2 * (c * e0 + 1))) ≤ (ν ^ 4 - c * (e0 * G0)) / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    nlinarith
  set k : ℝ := 2 * c / ν ^ 3 with hk
  have k0 : 0 ≤ k := by positivity
  set B : ℝ := e0 / (2 * ν) with hB
  have ksm : k * (G0 + ε) * B < 1 := by
    have e : k * (G0 + ε) * B = c * e0 * (G0 + ε) / ν ^ 4 := by
      rw [hk, hB]; field_simp
    rw [e, div_lt_one (pow_pos hν 4)]
    exact hε
  refine grad_unbounded hν hs hd hr hmax htop ((G0 + ε) / (1 - k * (G0 + ε) * B)) fun t t0 tT => ?_
  have hu : MildSolution 2 ν t u₀ u := hmax.mild t t0 ((ENNReal.ofReal_lt_iff_lt_toReal t0 htop).2 tT)
  have hm : ∀ s ∈ Icc 0 t, MildSolution 2 ν s u₀ u := fun s hs' =>
    hmax.mild s hs'.1 ((ENNReal.ofReal_lt_iff_lt_toReal hs'.1 htop).2 (lt_of_le_of_lt hs'.2 tT))
  have gc := gradSq_continuousOn hν t0 hs hu
  refine barrier (G := fun s => gradSq (u s)) k0 t0 (add_pos_of_nonneg_of_pos G00 ε0) gc (fun s _ => G0nn _)
    (fun s hs' => ?_) (fun s hs' => ?_) ksm t ⟨t0, le_rfl⟩
  · obtain ⟨iH, iS, hbal⟩ := gradient_balance hs'.1 hν (hm s hs') hd hr
    have iG : IntervalIntegrable (fun τ => c * gradSq (u τ) ^ 3 / ν ^ 3) volume 0 s := by
      refine ContinuousOn.intervalIntegrable_of_Icc hs'.1 ?_
      exact ((continuousOn_const.mul ((gc.mono (Icc_subset_Icc le_rfl hs'.2)).pow 3)).div_const _)
    have hS := intervalIntegral.integral_mono_on hs'.1 iS ((iH.const_mul ν).add iG)
      (fun τ hτ => hbound s hs'.1 u (hm s hs') τ hτ)
    rw [intervalIntegral.integral_add (iH.const_mul ν) iG, intervalIntegral.integral_const_mul] at hS
    have e : ∫ τ in (0:ℝ)..s, k * gradSq (u τ) ^ 3 = 2 * ∫ τ in (0:ℝ)..s, c * gradSq (u τ) ^ 3 / ν ^ 3 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      simp only [hk]
      ring
    have h0 : gradSq (u s) ≤ G0 + ∫ τ in (0:ℝ)..s, k * gradSq (u τ) ^ 3 := by
      rw [e]; linarith
    show gradSq (u s) ≤ G0 + ε + ∫ τ in (0:ℝ)..s, k * gradSq (u τ) ^ 3
    linarith
  · have en := (energy_identity hs'.1 hν (hm s hs') hd hr).2
    have n0 := hsNormSq_nn 0 (u s)
    rw [hB, le_div_iff₀ (by positivity)]
    rw [← he0] at en
    linarith

end Jacobs.Geometry.Continuation

#print axioms Jacobs.Geometry.Continuation.region_of_stretching
