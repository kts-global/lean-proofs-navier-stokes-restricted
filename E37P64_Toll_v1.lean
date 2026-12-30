import E37P64_Climb_v1

set_option autoImplicit false
set_option linter.all false

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon
open Jacobs.Geometry.HighSelf
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Climb

variable {T : ℝ} {u₀ : Field} {u : ℝ → Field} {Tstar : ENNReal}

theorem toll (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) {s : ℝ} (s0 : 0 ≤ s) (sT : s ≤ T) :
    Real.log (gradSq (u T)) - Real.log (gradSq (u s))
      ≤ 2 * chi 0 (u s) + 2 * ∫ x in s..T, x0 (u x) ^ 2 := by
  have hT : 0 ≤ T := s0.trans sT
  have sub : Icc s T ⊆ Icc (0:ℝ) T := Icc_subset_Icc s0 le_rfl
  obtain ⟨S, sS, _, hS⟩ := major hu hD
  have i1 : IntervalIntegrable (fun x => x1 0 (u x)) volume s T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le sT]; exact (x1_cont hT hu hD 0).mono sub
  have it : IntervalIntegrable (fun x => xt (u x)) volume s T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le sT]; exact (xt_cont hT hu hD).mono sub
  have a := log_growth hu hD h0 s0 sT
  have b := intervalIntegral.integral_mono_on sT it i1 fun x hx => by
    have := xt_split (Λ := 0) sS (hS x (sub hx)) le_rfl
    rwa [zero_mul, zero_add] at this
  have c := tail_step hu hD s0 sT le_rfl 0
  have d := chi_nn (f := u T) (Λ := 0)
  linarith

theorem doublings_toll (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) {s : ℝ} (s0 : 0 ≤ s)
    (sT : s ≤ T) (n : ℕ) (hn : 2 ^ n * gradSq (u s) ≤ gradSq (u T)) :
    n / 2 * Real.log 2 - chi 0 (u s) ≤ ∫ x in s..T, x0 (u x) ^ 2 := by
  have Gs := grad_pos_along one_pos hu hD h0 (t := s) ⟨s0, sT⟩
  have a := toll hu hD h0 s0 sT
  have b := Real.log_le_log (by positivity) hn
  rw [Real.log_mul (by positivity) Gs.ne', Real.log_pow] at b
  linarith

theorem global_of_supply_bounded (hD : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) {B : ℝ}
    (hB : ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tstar → ∫ x in (0:ℝ)..T, x0 (u x) ^ 2 ≤ B) : Tstar = ⊤ := by
  by_contra htop
  have Ts : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  obtain ⟨T, T0, TT, big, hu, -⟩ := Jacobs.Geometry.Price.later_level hD h0 hmax htop le_rfl Ts
    (Real.exp (Real.log (gradSq (u 0)) + 2 * chi 0 (u 0) + 2 * B))
  have a := toll hu hD h0 le_rfl T0
  have b := hB T T0 ((ENNReal.ofReal_lt_iff_lt_toReal T0 htop).2 TT)
  have G := grad_pos_along one_pos hu hD h0 (t := T) ⟨T0, le_rfl⟩
  have c := (Real.lt_log_iff_exp_lt G).2 big
  linarith

end Jacobs.Geometry.Climb
