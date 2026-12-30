import E37P52_Levels_v1

set_option autoImplicit false
set_option maxHeartbeats 2000000

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation
open Jacobs.Geometry.Converse
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Discarded

def Pq : ℝ := 512 / 3 * π ^ 2
def Jq (f : Field) : ℝ := Pq * total f / gradSq f - total f ^ 2
def Dq (f : Field) : ℝ := gradSq f / (4 * π ^ 2) - total f
def Hx (f : Field) : ℝ := lapSq f - 4 * π ^ 2 * gradSq f
def Nsq (f : Field) : ℝ := ∑' k, ∑ a, ‖nonlin f k a‖ ^ 2
def yv (f : Field) : ℝ := total f * lapSq f / gradSq f ^ 2 - 1
def sv (f : Field) : ℝ := total f * stretching f / gradSq f ^ 2

lemma P1_eq : Jacobs.Geometry.Centred.P1 1 = Pq := by
  unfold Jacobs.Geometry.Centred.P1 Pq; ring

lemma Pq_pos : 0 < Pq := by unfold Pq; positivity

lemma pi_sq_lo : (9.8596:ℝ) ≤ π ^ 2 := by nlinarith [Real.pi_gt_d2]
lemma pi_sq_hi : π ^ 2 ≤ (9.9225:ℝ) := by nlinarith [Real.pi_lt_d2, Real.pi_pos]

lemma le_of_pow4 {s b : ℝ} (hb : 0 ≤ b) (h : s ^ 4 ≤ b ^ 4) : s ≤ b := by
  have h1 : |s| ^ 4 = s ^ 4 := by
    rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  have := (pow_le_pow_iff_left₀ (abs_nonneg s) hb (by norm_num : (4:ℕ) ≠ 0)).1 (h1 ▸ h)
  exact (le_abs_self s).trans this

lemma amgm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 512 / 27 * x * y ^ 3 ≤ (y + 2 * x) ^ 4 := by
  have h : 0 ≤ (y - 6 * x) ^ 2 * (27 * y ^ 2 + 28 * x * y + 12 * x ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  nlinarith [h]

lemma dbl {x y : ℝ} (hx : 2 / 3 ≤ x) (hy : 0 ≤ y) (hy4 : y ≤ 4) :
    32 / 27 * x * (y ^ 2 * (y + 4) ^ 2) ≤ (y + 2 * x) ^ 4 := by
  obtain ⟨z, hz, rfl⟩ : ∃ z, 0 ≤ z ∧ x = 2 / 3 + z := ⟨x - 2 / 3, by linarith, by ring⟩
  have h1 : 8 * (y * (y + 4)) ≤ (3 * y + 4) ^ 2 := by nlinarith [sq_nonneg (y - 4)]
  have h2 : y * (y + 4) ≤ 2 * (3 * y + 4) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hy4) (show 0 ≤ y + 2 by linarith)]
  have u0 : 0 ≤ y * (y + 4) := mul_nonneg hy (by linarith)
  have t0 : 64 / 81 * (y * (y + 4)) ^ 2 ≤ (y + 4 / 3) ^ 4 := by
    have := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) u0) h1 2
    have e : (y + 4 / 3) ^ 4 = ((3 * y + 4) ^ 2) ^ 2 / 81 := by ring
    rw [e]; nlinarith [this]
  have t1 : 32 / 27 * (y * (y + 4)) ^ 2 ≤ 8 * (y + 4 / 3) ^ 3 := by
    have a : (y * (y + 4)) * (y * (y + 4)) ≤ (y * (y + 4)) * (2 * (3 * y + 4)) :=
      mul_le_mul_of_nonneg_left h2 u0
    have b : 8 * (y * (y + 4)) * (3 * y + 4) ≤ (3 * y + 4) ^ 2 * (3 * y + 4) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have e : 8 * (y + 4 / 3) ^ 3 = 8 * ((3 * y + 4) ^ 2 * (3 * y + 4)) / 27 := by ring
    rw [e]; nlinarith [a, b]
  have e : (y + 2 * (2 / 3 + z)) ^ 4 = (y + 4 / 3) ^ 4 + 8 * (y + 4 / 3) ^ 3 * z
      + 24 * (y + 4 / 3) ^ 2 * z ^ 2 + 32 * (y + 4 / 3) * z ^ 3 + 16 * z ^ 4 := by ring
  have r : 32 / 27 * (2 / 3 + z) * (y ^ 2 * (y + 4) ^ 2)
      = 64 / 81 * (y * (y + 4)) ^ 2 + 32 / 27 * (y * (y + 4)) ^ 2 * z := by ring
  rw [e, r]
  have p1 := mul_le_mul_of_nonneg_right t1 hz
  have p2 : 0 ≤ 24 * (y + 4 / 3) ^ 2 * z ^ 2 := by positivity
  have p3 : 0 ≤ 32 * (y + 4 / 3) * z ^ 3 := mul_nonneg (by linarith) (pow_nonneg hz 3)
  have p4 : 0 ≤ 16 * z ^ 4 := by positivity
  linarith

lemma cert_spread {y : ℝ} (hy : 4 ≤ y) : 839 / 90 * y ^ 3 ≤ (y + 1) ^ 4 := by
  obtain ⟨z, hz, rfl⟩ : ∃ z, 0 ≤ z ∧ y = 4 + z := ⟨y - 4, by linarith, by ring⟩
  nlinarith [pow_nonneg hz 2, pow_nonneg hz 3, pow_nonneg hz 4]

lemma cert_root {y : ℝ} (hy : 0 ≤ y) : 839 / 1152 * (y ^ 2 * (y + 81 / 25) ^ 2) ≤ (y + 1) ^ 4 := by
  have h : y * (y + 81 / 25) ≤ 6561 / 5600 * (y + 1) ^ 2 := by nlinarith [sq_nonneg (31 * y - 81)]
  have u0 : 0 ≤ y * (y + 81 / 25) := mul_nonneg hy (by linarith)
  have h2 := pow_le_pow_left₀ u0 h 2
  have e : y ^ 2 * (y + 81 / 25) ^ 2 = (y * (y + 81 / 25)) ^ 2 := by ring
  have e2 : (6561 / 5600 * (y + 1) ^ 2) ^ 2 = (6561 / 5600) ^ 2 * (y + 1) ^ 4 := by ring
  rw [e2] at h2
  rw [e]
  have p : 0 ≤ (y + 1) ^ 4 := by positivity
  nlinarith [h2, p]

variable {f : Field}

lemma Nsq_nn (f : Field) : 0 ≤ Nsq f :=
  tsum_nonneg fun k => Finset.sum_nonneg fun a _ => sq_nonneg _

lemma yv_nn (c : Cls f) (hG : 0 < gradSq f) : 0 ≤ yv f := by
  have h : gradSq f ^ 2 ≤ total f * lapSq f := (E37P20.field_balanced c.h3 c.div c.real c.mean).2
  unfold yv
  rw [le_sub_iff_add_le, le_div_iff₀ (pow_pos hG 2)]
  linarith

lemma eH_yv (hG : 0 < gradSq f) : total f * lapSq f = (yv f + 1) * gradSq f ^ 2 := by
  unfold yv; have := hG.ne'; field_simp; ring

lemma eS_sv (hG : 0 < gradSq f) : total f * stretching f = sv f * gradSq f ^ 2 := by
  unfold sv; have := hG.ne'; field_simp

lemma quartic (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f) :
    sv f ^ 4 ≤ total f ^ 2 * Nsq f ^ 2 * yv f ^ 2 / gradSq f ^ 4 := by
  have pair := Jacobs.Geometry.Centred.pairing_sq c he
  have y0 := yv_nn c hG
  have eD : total f * lapSq f - gradSq f ^ 2 = yv f * gradSq f ^ 2 := by rw [eH_yv hG]; ring
  rw [eD] at pair
  change total f * stretching f ^ 2 ≤ Nsq f * (yv f * gradSq f ^ 2) at pair
  have N0 := Nsq_nn f
  have s2 : sv f ^ 2 ≤ total f * Nsq f * yv f / gradSq f ^ 2 := by
    unfold sv
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (total f * stretching f) ^ 2 * gradSq f ^ 2
        = (total f * stretching f ^ 2) * (total f * gradSq f ^ 2) := by ring
      _ ≤ (Nsq f * (yv f * gradSq f ^ 2)) * (total f * gradSq f ^ 2) :=
          mul_le_mul_of_nonneg_right pair (mul_nonneg he.le (sq_nonneg _))
      _ = total f * Nsq f * yv f * (gradSq f ^ 2) ^ 2 := by ring
  have := pow_le_pow_left₀ (sq_nonneg (sv f)) s2 2
  calc sv f ^ 4 = (sv f ^ 2) ^ 2 := by ring
    _ ≤ (total f * Nsq f * yv f / gradSq f ^ 2) ^ 2 := this
    _ = _ := by rw [div_pow]; ring

lemma from_bound (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f) {κ W : ℝ} (hκ : 0 ≤ κ)
    (nb : κ * total f * Nsq f ^ 2 ≤ gradSq f ^ 5 * W) :
    sv f ^ 4 * κ ≤ total f * gradSq f * (yv f ^ 2 * W) := by
  have q := quartic c he hG
  calc sv f ^ 4 * κ ≤ (total f ^ 2 * Nsq f ^ 2 * yv f ^ 2 / gradSq f ^ 4) * κ :=
        mul_le_mul_of_nonneg_right q hκ
    _ = (κ * total f * Nsq f ^ 2) * (total f * yv f ^ 2 / gradSq f ^ 4) := by ring
    _ ≤ (gradSq f ^ 5 * W) * (total f * yv f ^ 2 / gradSq f ^ 4) :=
        mul_le_mul_of_nonneg_right nb
          (div_nonneg (mul_nonneg he.le (sq_nonneg _)) (pow_nonneg hG.le 4))
    _ = total f * gradSq f * (yv f ^ 2 * W) := by have := hG.ne'; field_simp

lemma s4_spread (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f) (hy : 4 ≤ yv f) :
    sv f ^ 4 * (9 * π ^ 2) ≤ total f * gradSq f * yv f ^ 3 := by
  have h5 : 5 * gradSq f ^ 2 ≤ total f * lapSq f := by
    rw [eH_yv hG]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have nb := Jacobs.Geometry.Centred.centred_spread c he hG h5
  have eD : total f * lapSq f - gradSq f ^ 2 = yv f * gradSq f ^ 2 := by rw [eH_yv hG]; ring
  rw [eD] at nb
  change 9 * π ^ 2 * total f * Nsq f ^ 2 < gradSq f ^ 3 * (yv f * gradSq f ^ 2) at nb
  have e : gradSq f ^ 3 * (yv f * gradSq f ^ 2) = gradSq f ^ 5 * yv f := by ring
  rw [e] at nb
  have h := from_bound c he hG (κ := 9 * π ^ 2) (by positivity) nb.le
  exact h.trans_eq (by ring)

lemma s4_double (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f) :
    sv f ^ 4 * (144 * π ^ 2) ≤ total f * gradSq f * (yv f ^ 2 * (yv f + 4) ^ 2) := by
  have nb := Jacobs.Geometry.Centred.centred_double c he hG
  change 144 * π ^ 2 * total f * Nsq f ^ 2
    < gradSq f * (total f * lapSq f + 3 * gradSq f ^ 2) ^ 2 at nb
  have e : gradSq f * (total f * lapSq f + 3 * gradSq f ^ 2) ^ 2 = gradSq f ^ 5 * (yv f + 4) ^ 2 := by
    rw [eH_yv hG]; ring
  rw [e] at nb
  exact from_bound c he hG (κ := 144 * π ^ 2) (by positivity) nb.le

lemma root_bound (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f) :
    576 / 5 * π ^ 2 * total f * Nsq f ^ 2 ≤ gradSq f ^ 5 * (yv f + 81 / 25) ^ 2 := by
  have y0 := yv_nn c hG
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = gradSq f / (5 * π ^ 2 * total f) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  have R : Jacobs.Geometry.Centred.Roots m m := ⟨m0.le, le_rfl, m0⟩
  have eW : Jacobs.Geometry.Centred.Wm m m f
      = (yv f + 81 / 25) * gradSq f ^ 2 / (16 * π ^ 4 * total f) := by
    unfold Jacobs.Geometry.Centred.Wm yv
    rw [hm]
    have := he.ne'
    have := hG.ne'
    have := Real.pi_ne_zero
    field_simp
    ring
  have W0 : 0 < Jacobs.Geometry.Centred.Wm m m f := by
    rw [eW]
    exact div_pos (mul_pos (by linarith) (pow_pos hG 2)) (by positivity)
  have h := Jacobs.Geometry.Centred.nonlin_sq_two_lt R c.h2 c.mean c.div hG W0
  change Nsq f < _ at h
  rw [eW] at h
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt m := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 m0
  have r2 : r ^ 2 = m := by rw [hr, Real.sq_sqrt m0.le]
  rw [← hr] at h
  have h1 : 24 * π ^ 2 * total f * (Nsq f * r) < (yv f + 81 / 25) * gradSq f ^ 3 := by
    have e : (2 / 3) * (2 * π ^ 2 / (r + r)) * ((yv f + 81 / 25) * gradSq f ^ 2 / (16 * π ^ 4 * total f))
        * gradSq f = (yv f + 81 / 25) * gradSq f ^ 3 / (24 * π ^ 2 * total f * r) := by
      have := r0.ne'
      have := he.ne'
      have := Real.pi_ne_zero
      field_simp
      ring
    rw [e, lt_div_iff₀ (by positivity)] at h
    linarith
  have N0 := Nsq_nn f
  have h2 := pow_le_pow_left₀ (mul_nonneg (by positivity) (mul_nonneg N0 r0.le)) h1.le 2
  have l : (24 * π ^ 2 * total f * (Nsq f * r)) ^ 2
      = (576 / 5 * π ^ 2 * total f * Nsq f ^ 2) * gradSq f := by
    have e : (24 * π ^ 2 * total f * (Nsq f * r)) ^ 2 = 576 * π ^ 4 * total f ^ 2 * Nsq f ^ 2 * r ^ 2 := by
      ring
    rw [e, r2, hm]
    have := he.ne'
    have := Real.pi_ne_zero
    field_simp
  have rr : ((yv f + 81 / 25) * gradSq f ^ 3) ^ 2
      = (gradSq f ^ 5 * (yv f + 81 / 25) ^ 2) * gradSq f := by ring
  rw [l, rr] at h2
  exact le_of_mul_le_mul_right h2 hG

lemma s4_root (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f) :
    sv f ^ 4 * (576 / 5 * π ^ 2) ≤ total f * gradSq f * (yv f ^ 2 * (yv f + 81 / 25) ^ 2) :=
  from_bound c he hG (by positivity) (root_bound c he hG)

lemma flux_s (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f)
    (h : 2 / 3 * Pq ≤ total f * gradSq f ∨ 4 ≤ yv f) :
    sv f ≤ yv f + 2 * (total f * gradSq f / Pq) := by
  have y0 := yv_nn c hG
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = total f * gradSq f / Pq := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; exact div_nonneg (mul_nonneg he.le hG.le) Pq_pos.le
  have eG : total f * gradSq f = x * (512 / 3 * π ^ 2) := by
    rw [hx]; unfold Pq; have := Real.pi_ne_zero; field_simp
  rw [← hx]
  have p : (0:ℝ) < π ^ 2 := by positivity
  refine le_of_pow4 (by linarith) ?_
  by_cases hy : 4 ≤ yv f
  · have a := s4_spread c he hG hy
    rw [eG] at a
    have b : sv f ^ 4 ≤ 512 / 27 * x * yv f ^ 3 := by
      refine le_of_mul_le_mul_right (a.trans_eq ?_) (show (0:ℝ) < 9 * π ^ 2 by positivity)
      ring
    exact b.trans (amgm x0 y0)
  · have hy4 : yv f ≤ 4 := (not_le.1 hy).le
    have x23 : 2 / 3 ≤ x := by
      rcases h with h | h
      · rw [hx, le_div_iff₀ Pq_pos]; exact h
      · exact absurd h hy
    have a := s4_double c he hG
    rw [eG] at a
    have b : sv f ^ 4 ≤ 32 / 27 * x * (yv f ^ 2 * (yv f + 4) ^ 2) := by
      refine le_of_mul_le_mul_right (a.trans_eq ?_) (show (0:ℝ) < 144 * π ^ 2 by positivity)
      ring
    exact b.trans (dbl x23 y0 hy4)

lemma slack_s (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f)
    (h : total f * gradSq f ≤ 2 / 3 * Pq) : sv f ≤ yv f + 4 / 3 := by
  have y0 := yv_nn c hG
  have p : (0:ℝ) < π ^ 2 := by positivity
  have h' : total f * gradSq f ≤ 2 / 3 * (512 / 3 * π ^ 2) := h
  refine le_of_pow4 (by linarith) ?_
  by_cases hy : 4 ≤ yv f
  · have a := s4_spread c he hG hy
    have b : sv f ^ 4 ≤ 512 / 27 * (2 / 3) * yv f ^ 3 := by
      refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 9 * π ^ 2 by positivity)
      refine a.trans ((mul_le_mul_of_nonneg_right h' (pow_nonneg y0 3)).trans_eq ?_)
      ring
    have d := amgm (x := 2 / 3) (by norm_num) y0
    have e : yv f + 2 * (2 / 3) = yv f + 4 / 3 := by ring
    rw [e] at d
    exact b.trans d
  · have hy4 : yv f ≤ 4 := (not_le.1 hy).le
    have a := s4_double c he hG
    have w : 0 ≤ yv f ^ 2 * (yv f + 4) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have b : sv f ^ 4 ≤ 32 / 27 * (2 / 3) * (yv f ^ 2 * (yv f + 4) ^ 2) := by
      refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 144 * π ^ 2 by positivity)
      refine a.trans ((mul_le_mul_of_nonneg_right h' w).trans_eq ?_)
      ring
    have d := dbl (x := 2 / 3) le_rfl y0 hy4
    have e : yv f + 2 * (2 / 3) = yv f + 4 / 3 := by ring
    rw [e] at d
    exact b.trans d

lemma radius_s (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f)
    (h : total f * gradSq f ≤ 839 / 10 * π ^ 2) : sv f ≤ yv f + 1 := by
  have y0 := yv_nn c hG
  have p : (0:ℝ) < π ^ 2 := by positivity
  refine le_of_pow4 (by linarith) ?_
  by_cases hy : 4 ≤ yv f
  · have a := s4_spread c he hG hy
    have b : sv f ^ 4 ≤ 839 / 90 * yv f ^ 3 := by
      refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 9 * π ^ 2 by positivity)
      refine a.trans ((mul_le_mul_of_nonneg_right h (pow_nonneg y0 3)).trans_eq ?_)
      ring
    exact b.trans (cert_spread hy)
  · have a := s4_root c he hG
    have w : 0 ≤ yv f ^ 2 * (yv f + 81 / 25) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have b : sv f ^ 4 ≤ 839 / 1152 * (yv f ^ 2 * (yv f + 81 / 25) ^ 2) := by
      refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 576 / 5 * π ^ 2 by positivity)
      refine a.trans ((mul_le_mul_of_nonneg_right h w).trans_eq ?_)
      ring
    exact b.trans (cert_root y0)

lemma radius_field (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f)
    (h : total f * gradSq f ≤ 839 / 10 * π ^ 2) : stretching f ≤ lapSq f := by
  have a := mul_le_mul_of_nonneg_right (radius_s c he hG h) (sq_nonneg (gradSq f))
  rw [← eS_sv hG, ← eH_yv hG] at a
  exact le_of_mul_le_mul_left a he

lemma slack_field (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f)
    (h : total f * gradSq f ≤ 2 / 3 * Pq) :
    total f * (stretching f - lapSq f) ≤ gradSq f ^ 2 / 3 := by
  have a := mul_le_mul_of_nonneg_right (slack_s c he hG h) (sq_nonneg (gradSq f))
  rw [← eS_sv hG] at a
  have e : (yv f + 4 / 3) * gradSq f ^ 2 = total f * lapSq f + gradSq f ^ 2 / 3 := by
    rw [eH_yv hG]; ring
  rw [e] at a
  linarith

lemma flux_field (c : Cls f) (he : 0 < total f) (hG : 0 < gradSq f)
    (h : 2 / 3 * Pq ≤ total f * gradSq f ∨ 4 ≤ yv f) :
    Pq * (total f * stretching f - total f * lapSq f + gradSq f ^ 2)
      ≤ 2 * total f * gradSq f ^ 3 := by
  have a := mul_le_mul_of_nonneg_right (flux_s c he hG h) (sq_nonneg (gradSq f))
  rw [← eS_sv hG] at a
  have e : (yv f + 2 * (total f * gradSq f / Pq)) * gradSq f ^ 2
      = total f * lapSq f - gradSq f ^ 2 + 2 * total f * gradSq f ^ 3 / Pq := by
    rw [eH_yv hG]; ring
  rw [e] at a
  have b : total f * stretching f - total f * lapSq f + gradSq f ^ 2
      ≤ 2 * total f * gradSq f ^ 3 / Pq := by linarith
  rw [le_div_iff₀ Pq_pos] at b
  linarith

variable {T : ℝ} {u₀ : Field} {u : ℝ → Field}

theorem grad_antitone_radius (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    (hT : 0 ≤ T) {a : ℝ} (ha : a ∈ Icc (0:ℝ) T) (h : total (u a) * gradSq (u a) ≤ 839 / 10 * π ^ 2) :
    AntitoneOn (fun s => gradSq (u s)) (Icc a T) := by
  have sub : Icc a T ⊆ Icc (0:ℝ) T := Icc_subset_Icc ha.1 le_rfl
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.sqrt (Real.sqrt (2517 / 5120)) := ⟨_, rfl⟩
  have θ4 : θ ^ 4 = 2517 / 5120 := by
    rw [hθ, show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
  have θ0 : 0 < θ := by rw [hθ]; exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))
  have θ1 : θ ≤ 1 := by
    rw [hθ, Real.sqrt_le_one, Real.sqrt_le_one]; norm_num
  have eP : θ ^ 4 * Jacobs.Geometry.Centred.P1 1 = 839 / 10 * π ^ 2 := by
    rw [θ4]; unfold Jacobs.Geometry.Centred.P1; ring
  have inv := Jacobs.Geometry.Centred.product_le one_pos hu hD h0 hT ha θ0 θ1 (h.trans eP.ge)
  refine antitoneOn_of_deriv_nonpos (convex_Icc a T) ((gradSq_cont hu).mono sub) (fun t ht => ?_)
    (fun t ht => ?_)
  · rw [interior_Icc] at ht ⊢
    have tI : t ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt ha.1 ht.1, ht.2⟩
    exact (gradSq_deriv one_pos hu hD tI).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht
    have tI : t ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt ha.1 ht.1, ht.2⟩
    have tc := Ioo_subset_Icc_self tI
    rw [(gradSq_deriv one_pos hu hD tI).deriv]
    have p := Jacobs.Geometry.Centred.pos_along one_pos hu hD h0 tc
    have c := cls_along one_pos hu hD tc
    have r := radius_field c p.1 p.2 ((inv t (Ioo_subset_Icc_self ht)).trans eP.le)
    linarith

theorem radius_region (hD : Data u₀) (hT : 0 ≤ T) (hu : MildSolution 2 1 T u₀ u)
    (h : total u₀ * gradSq u₀ ≤ 839 / 10 * π ^ 2) : hsNorm 1 (u T) ≤ hsNorm 1 u₀ := by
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
    exact Real.sqrt_nonneg _
  have e0 := Jacobs.Geometry.Levels.h1_split (hD.smooth 1)
  have eT := Jacobs.Geometry.Levels.h1_split
    (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hu.inHs T ⟨hT, le_rfl⟩) : InHs 1 (u T))
  have z : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT⟩
  have anti := grad_antitone_radius hu hD pos hT z (by rw [hu.initial]; exact h)
  have g := anti (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [hu.initial] at g
  unfold hsNorm
  refine Real.sqrt_le_sqrt ?_
  rw [eT, e0]
  exact add_le_add tl (div_le_div_of_nonneg_right g (by positivity))

theorem radius_norm (hD : Data u₀) (hT : 0 ≤ T) (hu : MildSolution 2 1 T u₀ u)
    (h : (hsNormSq 1 u₀) ^ 2 ≤ 839 / 10) : hsNorm 1 (u T) ≤ hsNorm 1 u₀ := by
  refine radius_region hD hT hu ?_
  have e0 := Jacobs.Geometry.Levels.h1_split (hD.smooth 1)
  have p2 : (0:ℝ) < π ^ 2 := by positivity
  have h4 : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = gradSq u₀ / (4 * π ^ 2) := ⟨_, rfl⟩
  have G : gradSq u₀ = 4 * π ^ 2 * g := by rw [hg, mul_div_cancel₀ _ h4]
  have am : 4 * (total u₀ * g) ≤ (hsNormSq 1 u₀) ^ 2 := by
    rw [e0, ← hg]; nlinarith [sq_nonneg (total u₀ - g)]
  calc total u₀ * gradSq u₀ = π ^ 2 * (4 * (total u₀ * g)) := by rw [G]; ring
    _ ≤ π ^ 2 * (839 / 10) := mul_le_mul_of_nonneg_left (am.trans h) p2.le
    _ = 839 / 10 * π ^ 2 := by ring

theorem radius_121_40 (hD : Data u₀) (hT : 0 ≤ T) (hu : MildSolution 2 1 T u₀ u)
    (h : hsNorm 1 u₀ ≤ 121 / 40) : hsNorm 1 (u T) ≤ hsNorm 1 u₀ := by
  refine radius_norm hD hT hu ?_
  have n0 : 0 ≤ hsNormSq 1 u₀ := by
    rw [Jacobs.Geometry.Levels.h1_split (hD.smooth 1)]
    exact add_nonneg (Jacobs.Geometry.Endpoint.total_nonneg' _) (div_nonneg (gradSq_nn _) (by positivity))
  have a : hsNormSq 1 u₀ ≤ (121 / 40) ^ 2 := (Real.sqrt_le_iff.1 h).2
  exact (pow_le_pow_left₀ n0 a 2).trans (by norm_num)

theorem radius_three (hD : Data u₀) (hT : 0 ≤ T) (hu : MildSolution 2 1 T u₀ u)
    (h : hsNorm 1 u₀ ≤ 3) : hsNorm 1 (u T) ≤ hsNorm 1 u₀ :=
  radius_121_40 hD hT hu (h.trans (by norm_num))

lemma Jq_deriv (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) {t : ℝ}
    (ht : t ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun s => Jq (u s)) (2 / gradSq (u t) ^ 2 * (2 * total (u t) * gradSq (u t) ^ 3
      - Pq * (total (u t) * stretching (u t) - total (u t) * lapSq (u t) + gradSq (u t) ^ 2))) t := by
  have tc := Ioo_subset_Icc_self ht
  have p := Jacobs.Geometry.Centred.pos_along one_pos hu hD h0 tc
  have d := (((total_deriv one_pos hu hD ht).const_mul Pq).div (gradSq_deriv one_pos hu hD ht) p.2.ne').sub
    ((total_deriv one_pos hu hD ht).pow 2)
  refine d.congr_deriv ?_
  have := p.2.ne'
  field_simp
  ring

lemma Jq_cont (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T) :
    ContinuousOn (fun s => Jq (u s)) (Icc 0 T) := by
  have tc := total_cont one_pos hu hD hT
  exact ((continuousOn_const.mul tc).div (gradSq_cont hu)
    (fun x hx => (Jacobs.Geometry.Centred.pos_along one_pos hu hD h0 hx).2.ne')).sub (tc.pow 2)

theorem Jq_monotone (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (h : ∀ t ∈ Icc a b, 2 / 3 * Pq ≤ total (u t) * gradSq (u t) ∨ 4 ≤ yv (u t)) :
    MonotoneOn (fun s => Jq (u s)) (Icc a b) := by
  have sub : Icc a b ⊆ Icc (0:ℝ) T := Icc_subset_Icc ha hb
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) ((Jq_cont hu hD h0 hT).mono sub)
    (f' := fun t => 2 / gradSq (u t) ^ 2 * (2 * total (u t) * gradSq (u t) ^ 3
      - Pq * (total (u t) * stretching (u t) - total (u t) * lapSq (u t) + gradSq (u t) ^ 2)))
    (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Icc] at ht ⊢
    have tI : t ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
    exact (Jq_deriv hu hD h0 tI).hasDerivWithinAt
  · rw [interior_Icc] at ht
    have tc : t ∈ Icc (0:ℝ) T := sub (Ioo_subset_Icc_self ht)
    have p := Jacobs.Geometry.Centred.pos_along one_pos hu hD h0 tc
    have q := flux_field (cls_along one_pos hu hD tc) p.1 p.2 (h t (Ioo_subset_Icc_self ht))
    exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (by linarith)

lemma grad_le_of_Jq {f : Field} (he : 0 < total f) (hG : 0 < gradSq f) {j : ℝ} (hj : 0 < j)
    (h : j ≤ Jq f) : gradSq f ≤ Pq / 2 / Real.sqrt j := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt j := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 hj
  have r2 : r ^ 2 = j := by rw [hr, Real.sq_sqrt hj.le]
  rw [← hr, le_div_iff₀ r0, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have a : (r ^ 2 + total f ^ 2) * gradSq f ≤ Pq * total f := by
    have b : r ^ 2 + total f ^ 2 ≤ Pq * total f / gradSq f := by
      rw [r2]; unfold Jq at h; linarith
    exact (le_div_iff₀ hG).1 b
  have am : 2 * total f * r ≤ r ^ 2 + total f ^ 2 := by nlinarith [sq_nonneg (r - total f)]
  have c := (mul_le_mul_of_nonneg_right am hG.le).trans a
  refine le_of_mul_le_mul_left ?_ he
  nlinarith [c]

lemma cube_antitone (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) T) (h : total (u a) * gradSq (u a) ≤ 2 / 3 * Pq) :
    AntitoneOn (fun s => gradSq (u s) ^ 3 * total (u s)) (Icc a T)
      ∧ ∀ t ∈ Icc a T, total (u t) * gradSq (u t) ≤ 2 / 3 * Pq := by
  have sub : Icc a T ⊆ Icc (0:ℝ) T := Icc_subset_Icc ha.1 le_rfl
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.sqrt (Real.sqrt (2 / 3)) := ⟨_, rfl⟩
  have θ4 : θ ^ 4 = 2 / 3 := by
    rw [hθ, show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
  have θ0 : 0 < θ := by rw [hθ]; exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))
  have θ1 : θ ≤ 1 := by
    rw [hθ, Real.sqrt_le_one, Real.sqrt_le_one]; norm_num
  have eP : θ ^ 4 * Jacobs.Geometry.Centred.P1 1 = 2 / 3 * Pq := by rw [θ4, P1_eq]
  have inv0 := Jacobs.Geometry.Centred.product_le one_pos hu hD h0 hT ha θ0 θ1 (h.trans eP.ge)
  have inv : ∀ t ∈ Icc a T, total (u t) * gradSq (u t) ≤ 2 / 3 * Pq :=
    fun t ht => (inv0 t ht).trans eP.le
  refine ⟨?_, inv⟩
  have cont : ContinuousOn (fun s => gradSq (u s) ^ 3 * total (u s)) (Icc a T) :=
    (((gradSq_cont hu).mono sub).pow 3).mul ((total_cont one_pos hu hD hT).mono sub)
  refine antitoneOn_of_deriv_nonpos (convex_Icc a T) cont (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Icc] at ht ⊢
    have tI : t ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt ha.1 ht.1, ht.2⟩
    exact (((gradSq_deriv one_pos hu hD tI).pow 3).mul
      (total_deriv one_pos hu hD tI)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at ht
    have tI : t ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt ha.1 ht.1, ht.2⟩
    have tc := Ioo_subset_Icc_self tI
    have d : HasDerivAt (fun s => gradSq (u s) ^ 3 * total (u s))
        (gradSq (u t) ^ 2 * (6 * (total (u t) * (stretching (u t) - lapSq (u t))) - 2 * gradSq (u t) ^ 2)) t := by
      refine (((gradSq_deriv one_pos hu hD tI).pow 3).mul (total_deriv one_pos hu hD tI)).congr_deriv ?_
      simp only [Pi.pow_apply]
      push_cast
      ring
    rw [d.deriv]
    have p := Jacobs.Geometry.Centred.pos_along one_pos hu hD h0 tc
    have q := slack_field (cls_along one_pos hu hD tc) p.1 p.2 (inv t (Ioo_subset_Icc_self ht))
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [sq_nonneg (gradSq (u t))])

theorem grad_after_two_thirds (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    (hT : 0 ≤ T) {a : ℝ} (ha : a ∈ Icc (0:ℝ) T) (h : total (u a) * gradSq (u a) ≤ 2 / 3 * Pq) :
    ∀ t ∈ Icc a T, gradSq (u t) ≤ 7 / 6 * gradSq (u a) := by
  intro t ht
  have sub : Icc a T ⊆ Icc (0:ℝ) T := Icc_subset_Icc ha.1 le_rfl
  have pa := Jacobs.Geometry.Centred.pos_along one_pos hu hD h0 ha
  have G0 := pa.2.le
  obtain ⟨anti, inv⟩ := cube_antitone hu hD h0 hT ha h
  have p2 : (0:ℝ) < π ^ 2 := by positivity
  have mid : ∀ s ∈ Icc a T, 839 / 10 * π ^ 2 ≤ total (u s) * gradSq (u s) →
      gradSq (u s) ≤ 7 / 6 * gradSq (u a) := by
    intro s hs big
    have am := anti (left_mem_Icc.2 ha.2) hs hs.1
    simp only at am
    have l : (839 / 10 * π ^ 2) * gradSq (u s) ^ 2 ≤ (2 / 3 * Pq) * gradSq (u a) ^ 2 := by
      calc (839 / 10 * π ^ 2) * gradSq (u s) ^ 2
          ≤ (total (u s) * gradSq (u s)) * gradSq (u s) ^ 2 := mul_le_mul_of_nonneg_right big (sq_nonneg _)
        _ = gradSq (u s) ^ 3 * total (u s) := by ring
        _ ≤ gradSq (u a) ^ 3 * total (u a) := am
        _ = (total (u a) * gradSq (u a)) * gradSq (u a) ^ 2 := by ring
        _ ≤ (2 / 3 * Pq) * gradSq (u a) ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    have sqle : gradSq (u s) ^ 2 ≤ (7 / 6 * gradSq (u a)) ^ 2 := by
      refine le_of_mul_le_mul_left (l.trans ?_) (show (0:ℝ) < 839 / 10 * π ^ 2 by positivity)
      unfold Pq
      have w : 0 ≤ π ^ 2 * gradSq (u a) ^ 2 := by positivity
      nlinarith [w]
    exact (pow_le_pow_iff_left₀ (gradSq_nn _) (by linarith) two_ne_zero).1 sqle
  by_cases h1 : total (u a) * gradSq (u a) ≤ 839 / 10 * π ^ 2
  · have m := grad_antitone_radius hu hD h0 hT ha h1 (left_mem_Icc.2 ha.2) ht ht.1
    simp only at m
    linarith
  have h1' := (not_le.1 h1).le
  by_cases h2 : 839 / 10 * π ^ 2 ≤ total (u t) * gradSq (u t)
  · exact mid t ht h2
  have h2' := (not_le.1 h2).le
  have sub2 : Icc a t ⊆ Icc a T := Icc_subset_Icc le_rfl ht.2
  have pc := Jacobs.Geometry.Centred.prod_cont one_pos hu hD hT
  obtain ⟨σ, hσ, eσ⟩ : (839 / 10 * π ^ 2) ∈ (fun s => total (u s) * gradSq (u s)) '' Icc a t :=
    intermediate_value_Icc' ht.1 (pc.mono (sub2.trans sub)) ⟨h2', h1'⟩
  have σT : σ ∈ Icc a T := sub2 hσ
  replace eσ : total (u σ) * gradSq (u σ) = 839 / 10 * π ^ 2 := eσ
  have m := grad_antitone_radius hu hD h0 hT (sub σT) eσ.le (left_mem_Icc.2 σT.2) ⟨hσ.2, ht.2⟩ hσ.2
  simp only at m
  exact m.trans (mid σ σT eσ.ge)

theorem grad_of_Jq (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T)
    {a j : ℝ} (ha : a ∈ Icc (0:ℝ) T) (hj : 0 < j) (h : j ≤ Jq (u a)) :
    ∀ t ∈ Icc a T, gradSq (u t) ≤ 7 / 12 * Pq / Real.sqrt j := by
  intro t ht
  have sub : Icc a T ⊆ Icc (0:ℝ) T := Icc_subset_Icc ha.1 le_rfl
  have pa := Jacobs.Geometry.Centred.pos_along one_pos hu hD h0 ha
  have P0 := Pq_pos
  have inP : total (u a) * gradSq (u a) ≤ Pq := by
    have b : 0 < Pq * total (u a) / gradSq (u a) - total (u a) ^ 2 := lt_of_lt_of_le hj h
    rw [sub_pos, lt_div_iff₀ pa.2] at b
    have c : total (u a) * (total (u a) * gradSq (u a)) < total (u a) * Pq := by nlinarith [b]
    exact (lt_of_mul_lt_mul_left c pa.1.le).le
  have anti := Jacobs.Geometry.Centred.product_antitone_from one_pos hu hD h0 hT ha one_pos le_rfl
    (by rw [one_pow, one_mul, P1_eq]; exact inP)
  have high : ∀ s ∈ Icc a T, 2 / 3 * Pq ≤ total (u s) * gradSq (u s) →
      gradSq (u s) ≤ Pq / 2 / Real.sqrt j := by
    intro s hs big
    have mono := Jq_monotone hu hD h0 hT ha.1 hs.2 (fun r hr => Or.inl (by
      have m := anti ⟨hr.1, hr.2.trans hs.2⟩ hs hr.2
      simp only at m
      exact big.trans m))
    have m := mono (left_mem_Icc.2 hs.1) (right_mem_Icc.2 hs.1) hs.1
    simp only at m
    have ps := Jacobs.Geometry.Centred.pos_along one_pos hu hD h0 (sub hs)
    exact grad_le_of_Jq ps.1 ps.2 hj (h.trans m)
  have B0 : 0 ≤ Pq / 2 / Real.sqrt j := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have fin : 7 / 12 * Pq / Real.sqrt j = 7 / 6 * (Pq / 2 / Real.sqrt j) := by ring
  rw [fin]
  by_cases h1 : 2 / 3 * Pq ≤ total (u t) * gradSq (u t)
  · exact (high t ht h1).trans (by linarith)
  have h1' := (not_le.1 h1).le
  have ga : gradSq (u a) ≤ Pq / 2 / Real.sqrt j := grad_le_of_Jq pa.1 pa.2 hj h
  by_cases h2 : total (u a) * gradSq (u a) ≤ 2 / 3 * Pq
  · exact (grad_after_two_thirds hu hD h0 hT ha h2 t ht).trans (by linarith)
  have h2' := (not_le.1 h2).le
  have sub2 : Icc a t ⊆ Icc a T := Icc_subset_Icc le_rfl ht.2
  have pc := Jacobs.Geometry.Centred.prod_cont one_pos hu hD hT
  obtain ⟨σ, hσ, eσ⟩ : (2 / 3 * Pq) ∈ (fun s => total (u s) * gradSq (u s)) '' Icc a t :=
    intermediate_value_Icc' ht.1 (pc.mono (sub2.trans sub)) ⟨h1', h2'⟩
  have σT : σ ∈ Icc a T := sub2 hσ
  replace eσ : total (u σ) * gradSq (u σ) = 2 / 3 * Pq := eσ
  have m := grad_after_two_thirds hu hD h0 hT (sub σT) eσ.le t ⟨hσ.2, ht.2⟩
  exact m.trans (mul_le_mul_of_nonneg_left (high σ σT eσ.ge) (by norm_num))

theorem growth_bound (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) (hT : 0 ≤ T)
    {a x : ℝ} (ha : a ∈ Icc (0:ℝ) T) (hx : total (u a) * gradSq (u a) = x * Pq) (x0 : 0 < x) (x1 : x < 1) :
    ∀ t ∈ Icc a T, gradSq (u t) ≤ 7 / 12 * gradSq (u a) / Real.sqrt (x * (1 - x)) := by
  intro t ht
  have pa := Jacobs.Geometry.Centred.pos_along one_pos hu hD h0 ha
  have P0 := Pq_pos
  have w0 : 0 < x * (1 - x) := mul_pos x0 (by linarith)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (x * (1 - x)) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 w0
  have r2 : r ^ 2 = x * (1 - x) := by rw [hr, Real.sq_sqrt w0.le]
  have eJ : Jq (u a) = (total (u a) * r / x) ^ 2 := by
    have e1 : Pq = total (u a) * gradSq (u a) / x := by
      rw [hx]; have := x0.ne'; field_simp
    unfold Jq
    rw [e1, div_pow, mul_pow, r2]
    have := x0.ne'
    have := pa.2.ne'
    field_simp
  have q0 : 0 < total (u a) * r / x := div_pos (mul_pos pa.1 r0) x0
  have b := grad_of_Jq hu hD h0 hT ha (pow_pos q0 2) eJ.ge t ht
  rw [Real.sqrt_sq q0.le] at b
  refine b.trans_eq ?_
  rw [← hr]
  have e2 : Pq = total (u a) * gradSq (u a) / x := by
    rw [hx]; have := x0.ne'; field_simp
  rw [e2]
  have := x0.ne'
  have := pa.1.ne'
  have := r0.ne'
  field_simp

theorem singular_invariant (hD : Data u₀) (h0 : 0 < total u₀) {Tstar : ENNReal}
    (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) {t : ℝ} (ht : 0 ≤ t)
    (htT : t < Tstar.toReal) :
    MonotoneOn (fun s => Jq (u s)) (Icc 0 t) ∧ Jq (u t) < 0 := by
  have hu : MildSolution 2 1 t u₀ u :=
    hmax.mild t ht ((ENNReal.ofReal_lt_iff_lt_toReal ht htop).2 htT)
  have P0 := Pq_pos
  have floor : ∀ s ∈ Icc (0:ℝ) t, Pq < total (u s) * gradSq (u s) := by
    intro s hs
    have f := Jacobs.Geometry.Centred.product_floor hD h0 hmax htop hs.1 (lt_of_le_of_lt hs.2 htT)
    rwa [P1_eq] at f
  refine ⟨Jq_monotone hu hD h0 ht le_rfl le_rfl (fun s hs => Or.inl ?_), ?_⟩
  · have f := floor s hs
    linarith
  have tt : t ∈ Icc (0:ℝ) t := right_mem_Icc.2 ht
  have p := Jacobs.Geometry.Centred.pos_along one_pos hu hD h0 tt
  have f := floor t tt
  unfold Jq
  rw [sub_neg, div_lt_iff₀ p.2]
  have := mul_lt_mul_of_pos_left f p.1
  nlinarith [this]

def shell : Finset Mode :=
  (Fintype.piFinset fun _ : Fin 3 => ({-1, 0, 1} : Finset ℤ)).filter
    fun k => k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = 1

lemma shell_card : shell.card = 6 := by decide

lemma modeSq_three (k : Mode) : modeSq k = ((k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 : ℤ) : ℝ) := by
  unfold modeSq
  rw [Fin.sum_univ_three]
  push_cast
  ring

lemma mem_shell {k : Mode} (h0 : k ≠ 0) (h : modeSq k ≤ 1) : k ∈ shell := by
  rw [modeSq_three] at h
  have hz : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 ≤ (1:ℤ) := by exact_mod_cast h
  have a0 := sq_nonneg (k 0)
  have a1 := sq_nonneg (k 1)
  have a2 := sq_nonneg (k 2)
  have b : ∀ i, -1 ≤ k i ∧ k i ≤ 1 := by
    intro i
    have si : k i ^ 2 ≤ 1 := by
      fin_cases i
      · show k 0 ^ 2 ≤ 1
        omega
      · show k 1 ^ 2 ≤ 1
        omega
      · show k 2 ^ 2 ≤ 1
        omega
    constructor <;> nlinarith [si]
  have one : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = 1 := by
    have nz : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 ≠ 0 := by
      intro z
      have z0 : k 0 ^ 2 = 0 := by omega
      have z1 : k 1 ^ 2 = 0 := by omega
      have z2 : k 2 ^ 2 = 0 := by omega
      apply h0
      funext i
      fin_cases i
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 z0
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 z1
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 z2
    omega
  unfold shell
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => ?_, one⟩
  have := b i
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

lemma shell_modeSq {k : Mode} (h : k ∈ shell) : modeSq k = 1 := by
  unfold shell at h
  rw [Finset.mem_filter] at h
  rw [modeSq_three, h.2]
  norm_num

lemma two_le_modeSq {k : Mode} (h : ¬ modeSq k ≤ 1) : 2 ≤ modeSq k := by
  rw [modeSq_three] at h ⊢
  have a : (1:ℤ) < k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by exact_mod_cast (not_le.1 h)
  have b : (2:ℤ) ≤ k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by omega
  exact_mod_cast b

lemma one_le_modeSq {k : Mode} (h : k ≠ 0) : 1 ≤ modeSq k := by
  by_cases c : modeSq k ≤ 1
  · exact (shell_modeSq (mem_shell h c)).ge
  · linarith [two_le_modeSq c]

def tail (f : Field) : Field := fun k => if modeSq k ≤ 1 then 0 else f k

lemma tail_zero (f : Field) : tail f 0 = 0 := by
  have : modeSq (0 : Mode) ≤ 1 := by unfold modeSq; simp
  unfold tail; rw [if_pos this]

lemma inHs_tail {s : ℝ} {f : Field} (h : InHs s f) : InHs s (tail f) := by
  intro i
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (h i)
  unfold tail
  dsimp only
  split_ifs
  · simp only [Pi.zero_apply, norm_zero]
    rw [zero_pow two_ne_zero, mul_zero]
    positivity
  · exact le_rfl

lemma modeE_tail (f : Field) (k : Mode) : modeE (tail f) k = if modeSq k ≤ 1 then 0 else modeE f k := by
  unfold modeE tail
  split_ifs <;> simp

lemma modeE_zero_of {f : Field} (h0 : f 0 = 0) : modeE f 0 = 0 := by
  unfold modeE; rw [h0]; simp

lemma D_term_nn {f : Field} (h0 : f 0 = 0) (k : Mode) : 0 ≤ (modeSq k - 1) * modeE f k := by
  by_cases hk : k = 0
  · subst hk; rw [modeE_zero_of h0, mul_zero]
  · exact mul_nonneg (by linarith [one_le_modeSq hk]) (modeE_nn f k)

lemma H_term_eq (k : Mode) (x : ℝ) :
    (waveSq k ^ 2 - 4 * π ^ 2 * waveSq k) * x = 16 * π ^ 4 * modeSq k * ((modeSq k - 1) * x) := by
  unfold waveSq; ring

lemma H_term_nn {f : Field} (h0 : f 0 = 0) (k : Mode) :
    0 ≤ (waveSq k ^ 2 - 4 * π ^ 2 * waveSq k) * modeE f k := by
  rw [H_term_eq]
  have m : 0 ≤ modeSq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact mul_nonneg (mul_nonneg (by positivity) m) (D_term_nn h0 k)

lemma hasSum_D {f : Field} (h : InHs 2 f) : HasSum (fun k => (modeSq k - 1) * modeE f k) (Dq f) := by
  have s0 := (summable_modeE h).hasSum
  have s1 := (gradSum_summable h).hasSum
  have a := (s1.div_const (4 * π ^ 2)).sub s0
  refine a.congr_fun fun k => ?_
  unfold waveSq
  have := Real.pi_ne_zero
  field_simp

lemma hasSum_Hx {f : Field} (h : InHs 2 f) :
    HasSum (fun k => (waveSq k ^ 2 - 4 * π ^ 2 * waveSq k) * modeE f k) (Hx f) := by
  have s1 := (gradSum_summable h).hasSum
  have s2 := (lap_split h).summable.hasSum
  have a := s2.sub (s1.mul_left (4 * π ^ 2))
  refine a.congr_fun fun k => ?_
  ring

lemma Dq_nn {f : Field} (h : InHs 2 f) (h0 : f 0 = 0) : 0 ≤ Dq f :=
  (hasSum_D h).nonneg fun k => D_term_nn h0 k

lemma Hx_nn {f : Field} (h : InHs 2 f) (h0 : f 0 = 0) : 0 ≤ Hx f :=
  (hasSum_Hx h).nonneg fun k => H_term_nn h0 k

lemma tail_total {f : Field} (h : InHs 2 f) (h0 : f 0 = 0) : total (tail f) ≤ Dq f := by
  refine hasSum_le (fun k => ?_) (summable_modeE (inHs_tail h)).hasSum (hasSum_D h)
  rw [modeE_tail]
  split_ifs with c
  · exact D_term_nn h0 k
  · have := two_le_modeSq c
    exact le_mul_of_one_le_left (modeE_nn f k) (by linarith)

lemma tail_grad {f : Field} (h : InHs 2 f) (h0 : f 0 = 0) : gradSq (tail f) ≤ 8 * π ^ 2 * Dq f := by
  refine hasSum_le (fun k => ?_) (gradSum_summable (inHs_tail h)).hasSum ((hasSum_D h).mul_left (8 * π ^ 2))
  rw [modeE_tail]
  split_ifs with c
  · rw [mul_zero]; exact mul_nonneg (by positivity) (D_term_nn h0 k)
  · have m := two_le_modeSq c
    have w : waveSq k ≤ 8 * π ^ 2 * (modeSq k - 1) := by
      unfold waveSq
      have p : (0:ℝ) ≤ π ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left m p]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right w (modeE_nn f k)

lemma tail_lap {f : Field} (h : InHs 2 f) (h0 : f 0 = 0) : lapSq (tail f) ≤ 2 * Hx f := by
  refine hasSum_le (fun k => ?_) (lap_split (inHs_tail h)).summable.hasSum ((hasSum_Hx h).mul_left 2)
  rw [modeE_tail]
  split_ifs with c
  · rw [mul_zero]; exact mul_nonneg (by norm_num) (H_term_nn h0 k)
  · have m := two_le_modeSq c
    have w : waveSq k ^ 2 ≤ 2 * (waveSq k ^ 2 - 4 * π ^ 2 * waveSq k) := by
      have e : 2 * (waveSq k ^ 2 - 4 * π ^ 2 * waveSq k) - waveSq k ^ 2
          = 16 * π ^ 4 * (modeSq k * (modeSq k - 2)) := by unfold waveSq; ring
      have p : 0 ≤ 16 * π ^ 4 * (modeSq k * (modeSq k - 2)) :=
        mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right w (modeE_nn f k)

lemma amp_split {f : Field} (h0 : f 0 = 0) (k : Mode) :
    Jacobs.Geometry.Agmon.amp f k
      = (if k ∈ shell then Jacobs.Geometry.Agmon.amp f k else 0) + Jacobs.Geometry.Agmon.amp (tail f) k := by
  have z : toE (0 : Vec) = 0 := rfl
  unfold Jacobs.Geometry.Agmon.amp
  by_cases hk : k = 0
  · subst hk
    rw [h0, tail_zero, z, norm_zero]
    simp
  by_cases c : modeSq k ≤ 1
  · have t : tail f k = 0 := by unfold tail; rw [if_pos c]
    rw [if_pos (mem_shell hk c), t, z, norm_zero, add_zero]
  · have ns : k ∉ shell := fun m => c (shell_modeSq m).le
    have t : tail f k = f k := by unfold tail; rw [if_neg c]
    rw [if_neg ns, t, zero_add]

lemma amp_bound {f : Field} (h : InHs 2 f) (h0 : f 0 = 0) :
    ∑' k, Jacobs.Geometry.Agmon.amp f k
      ≤ Real.sqrt (6 * total f) + Real.sqrt (2 * Real.sqrt (Dq f * Hx f)) := by
  have D0 := Dq_nn h h0
  have X0 := Hx_nn h h0
  have l := Jacobs.Geometry.Agmon.l1_sq_le (inHs_tail h) (tail_zero f)
  have s1 : HasSum (fun k => if k ∈ shell then Jacobs.Geometry.Agmon.amp f k else 0)
      (∑ k ∈ shell, Jacobs.Geometry.Agmon.amp f k) := by
    have a : HasSum (fun k => if k ∈ shell then Jacobs.Geometry.Agmon.amp f k else 0)
        (∑ k ∈ shell, if k ∈ shell then Jacobs.Geometry.Agmon.amp f k else 0) :=
      hasSum_sum_of_ne_finset_zero fun b hb => if_neg hb
    rwa [Finset.sum_congr rfl fun k hk => if_pos hk] at a
  have all := (s1.add l.1.hasSum).congr_fun (amp_split h0)
  rw [all.tsum_eq]
  refine add_le_add ?_ ?_
  · refine Real.le_sqrt_of_sq_le ?_
    have cs := sq_sum_le_card_mul_sum_sq (s := shell) (f := fun k => Jacobs.Geometry.Agmon.amp f k)
    rw [shell_card] at cs
    refine cs.trans ?_
    have e : ∑ k ∈ shell, Jacobs.Geometry.Agmon.amp f k ^ 2 = ∑ k ∈ shell, modeE f k :=
      Finset.sum_congr rfl fun k _ => Jacobs.Geometry.Agmon.amp_sq f k
    rw [e]
    have le : ∑ k ∈ shell, modeE f k ≤ total f :=
      (summable_modeE h).sum_le_tsum shell fun k _ => modeE_nn f k
    exact_mod_cast mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 6)
  · refine Real.le_sqrt_of_sq_le (l.2.trans ?_)
    have g := tail_grad h h0
    have q := tail_lap h h0
    have prod : gradSq (tail f) * lapSq (tail f) ≤ (4 * π) ^ 2 * (Dq f * Hx f) := by
      have L0 : 0 ≤ lapSq (tail f) :=
        (lap_split (inHs_tail h)).summable.hasSum.nonneg fun k => mul_nonneg (sq_nonneg _) (modeE_nn _ _)
      refine (mul_le_mul g q L0 (mul_nonneg (by positivity) D0)).trans_eq ?_
      ring
    have r := Real.sqrt_le_sqrt prod
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : (0:ℝ) ≤ 4 * π)] at r
    refine (div_le_div_of_nonneg_right r (by positivity)).trans_eq ?_
    have := Real.pi_ne_zero
    field_simp
    ring

lemma Nsq_le {f : Field} (h : InHs 2 f) (h0 : f 0 = 0) :
    Nsq f ≤ (∑' k, Jacobs.Geometry.Agmon.amp f k) ^ 2 * gradSq f := by
  have l := Jacobs.Geometry.Agmon.l1_sq_le h h0
  refine Real.tsum_le_of_sum_le (fun k => Finset.sum_nonneg fun a _ => sq_nonneg _) (fun s => ?_)
  have q := Jacobs.Geometry.Agmon.nonlin_sum_sq_le h l.1 s
  refine le_trans (le_of_eq ?_) q
  exact Finset.sum_congr rfl fun k _ => (norm_toE_sq _).symm

lemma shift_pairing {f : Field} (c : Cls f) : stretching f ^ 2 ≤ Nsq f * Hx f := by
  have hs := stretching_survives c.h3 c.div c.real
  have ht := transfer_cancels c.h2 c.div c.real
  have h : HasSum (fun k => (waveSq k - 4 * π ^ 2) * transfer f k) (-stretching f) := by
    have a := hs.sub (ht.mul_left (4 * π ^ 2))
    rw [mul_zero, sub_zero] at a
    exact a.congr_fun fun k => by ring
  have nsum : Summable (modeE (nonlin f)) := E37P16.nonlin_modeE_summable c.h2 c.mean
  have Hs := hasSum_Hx c.h2
  have nn := H_term_nn c.mean
  have X0 := Hx_nn c.h2 c.mean
  have bound : ∀ s : Finset Mode, |∑ k ∈ s, (waveSq k - 4 * π ^ 2) * transfer f k|
      ≤ Real.sqrt (Hx f) * Real.sqrt (Nsq f) := by
    intro s
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have pt : ∀ k, |(waveSq k - 4 * π ^ 2) * transfer f k|
        ≤ Real.sqrt ((waveSq k ^ 2 - 4 * π ^ 2 * waveSq k) * modeE f k) * Real.sqrt (modeE (nonlin f) k) := by
      intro k
      rw [← Real.sqrt_mul (nn k), ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have t := E37P16.transfer_sq_le f k
      have w : (waveSq k - 4 * π ^ 2) ^ 2 * modeE f k
          ≤ (waveSq k ^ 2 - 4 * π ^ 2 * waveSq k) * modeE f k := by
        by_cases hk : k = 0
        · subst hk; rw [modeE_zero_of c.mean, mul_zero, mul_zero]
        refine mul_le_mul_of_nonneg_right ?_ (modeE_nn f k)
        have m := one_le_modeSq hk
        have e : (waveSq k ^ 2 - 4 * π ^ 2 * waveSq k) - (waveSq k - 4 * π ^ 2) ^ 2
            = 16 * π ^ 4 * (modeSq k - 1) := by unfold waveSq; ring
        have p : 0 ≤ 16 * π ^ 4 * (modeSq k - 1) := mul_nonneg (by positivity) (by linarith)
        linarith
      calc ((waveSq k - 4 * π ^ 2) * transfer f k) ^ 2
          = (waveSq k - 4 * π ^ 2) ^ 2 * transfer f k ^ 2 := by ring
        _ ≤ (waveSq k - 4 * π ^ 2) ^ 2 * (modeE (nonlin f) k * modeE f k) :=
            mul_le_mul_of_nonneg_left t (sq_nonneg _)
        _ = ((waveSq k - 4 * π ^ 2) ^ 2 * modeE f k) * modeE (nonlin f) k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right w (modeE_nn _ _)
    refine (Finset.sum_le_sum fun k _ => pt k).trans ?_
    refine (Real.sum_sqrt_mul_sqrt_le s nn (fun k => modeE_nn (nonlin f) k)).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt (sum_le_hasSum s (fun k _ => nn k) Hs)) (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact nsum.sum_le_tsum s fun k _ => modeE_nn _ _
  have lim : Tendsto (fun s : Finset Mode => ∑ k ∈ s, (waveSq k - 4 * π ^ 2) * transfer f k) atTop
      (𝓝 (-stretching f)) := h
  have a := le_of_tendsto' lim.abs bound
  rw [abs_neg] at a
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs, mul_pow, Real.sq_sqrt X0, Real.sq_sqrt (Nsq_nn f)] at b
  linarith

lemma stretch_near {f : Field} (c : Cls f) : stretching f - Hx f
    ≤ 6 * total f * gradSq f + gradSq f ^ 2 * Dq f := by
  have D0 := Dq_nn c.h2 c.mean
  have X0 := Hx_nn c.h2 c.mean
  have G0 := gradSq_nn f
  have e0 := Jacobs.Geometry.Endpoint.total_nonneg' f
  have A0 : 0 ≤ ∑' k, Jacobs.Geometry.Agmon.amp f k := tsum_nonneg (Jacobs.Geometry.Agmon.amp_nn f)
  have sp := shift_pairing c
  have nb := Nsq_le c.h2 c.mean
  have ab := amp_bound c.h2 c.mean
  have a : |stretching f| ≤ (∑' k, Jacobs.Geometry.Agmon.amp f k) * Real.sqrt (gradSq f) * Real.sqrt (Hx f) := by
    have b : stretching f ^ 2
        ≤ ((∑' k, Jacobs.Geometry.Agmon.amp f k) * Real.sqrt (gradSq f) * Real.sqrt (Hx f)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt G0, Real.sq_sqrt X0]
      exact sp.trans (mul_le_mul_of_nonneg_right nb X0)
    exact (pow_le_pow_iff_left₀ (abs_nonneg _)
      (mul_nonneg (mul_nonneg A0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) two_ne_zero).1
      (by rw [sq_abs]; exact b)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt (Real.sqrt (Hx f)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.sqrt (Real.sqrt (Dq f)) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = Real.sqrt (6 * total f) * Real.sqrt (gradSq f) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = Real.sqrt 2 * q * Real.sqrt (gradSq f) := ⟨_, rfl⟩
  have r2 : r ^ 2 = Real.sqrt (Hx f) := by rw [hr, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have q2 : q ^ 2 = Real.sqrt (Dq f) := by rw [hq, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have r4 : r ^ 4 = Hx f := by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, r2, Real.sq_sqrt X0]
  have q4 : q ^ 4 = Dq f := by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, q2, Real.sq_sqrt D0]
  have r0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have q0 : 0 ≤ q := by rw [hq]; exact Real.sqrt_nonneg _
  have β0 : 0 ≤ β := by rw [hβ]; exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) q0) (Real.sqrt_nonneg _)
  have t : Real.sqrt (2 * Real.sqrt (Dq f * Hx f)) = Real.sqrt 2 * q * r := by
    have e : 2 * Real.sqrt (Dq f * Hx f) = (Real.sqrt 2 * q * r) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), q2, r2, Real.sqrt_mul D0]
      ring
    rw [e, Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) q0) r0)]
  rw [t] at ab
  have s1 : |stretching f| ≤ z * r ^ 2 + β * r ^ 3 := by
    have m := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ab (Real.sqrt_nonneg (gradSq f))) (Real.sqrt_nonneg (Hx f))
    refine (a.trans m).trans_eq ?_
    rw [← r2, hz, hβ]
    ring
  have y1 : z * r ^ 2 ≤ r ^ 4 / 4 + z ^ 2 := by nlinarith [sq_nonneg (r ^ 2 / 2 - z)]
  have y2 : β * r ^ 3 ≤ 3 * r ^ 4 / 4 + β ^ 4 / 4 := by
    have w : 0 ≤ (r - β) ^ 2 * (3 * r ^ 2 + 2 * r * β + β ^ 2) := mul_nonneg (sq_nonneg _) (by positivity)
    nlinarith [w]
  have z2 : z ^ 2 = 6 * total f * gradSq f := by
    rw [hz, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt G0]
  have b4 : β ^ 4 = 4 * gradSq f ^ 2 * Dq f := by
    have e : β ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 * q ^ 4 * (Real.sqrt (gradSq f) ^ 2) ^ 2 := by rw [hβ]; ring
    rw [e, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt G0, q4]
    ring
  have := le_abs_self (stretching f)
  linarith

lemma grad_Dq (f : Field) : gradSq f = 4 * π ^ 2 * (total f + Dq f) := by
  unfold Dq; have := Real.pi_ne_zero; field_simp; ring

theorem window {b : ℝ} (hu : MildSolution 2 1 b u₀ u) (hD : Data u₀) (hD0 : Dq u₀ ≤ 1 / 20)
    (he0 : 13 / 2 ≤ total u₀) (he1 : total u₀ ≤ 33 / 5) (hb : 0 ≤ b) (hbt : b ≤ 1 / 20000) :
    ∀ t ∈ Icc (0:ℝ) b, Dq (u t) ≤ 1 / 10 ∧ 129 / 20 ≤ total (u t) ∧ total (u t) ≤ 33 / 5
      ∧ Jq u₀ + Pq / 2 * t ≤ Jq (u t) := by
  have h0 : 0 < total u₀ := by linarith
  have pl := pi_sq_lo
  have pu := pi_sq_hi
  have p2 : (0:ℝ) < π ^ 2 := by positivity
  have le_e : ∀ t ∈ Icc (0:ℝ) b, total (u t) ≤ 33 / 5 := by
    intro t ht
    have en := energy_along one_pos hu hD ht
    have nn : 0 ≤ ∫ τ in (0:ℝ)..t, gradSq (u τ) :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ => gradSq_nn _
    linarith
  have cl : ∀ t ∈ Icc (0:ℝ) b, Cls (u t) := fun t ht => cls_along one_pos hu hD ht
  have Dn : ∀ t ∈ Icc (0:ℝ) b, 0 ≤ Dq (u t) := fun t ht => Dq_nn (cl t ht).h2 (cl t ht).mean
  have pos := fun t (ht : t ∈ Icc (0:ℝ) b) => Jacobs.Geometry.Centred.pos_along one_pos hu hD h0 ht
  have boot : ∀ ⦃t⦄, t ∈ Icc (0:ℝ) b → Dq (u t) ≤ 1 / 20 + 900 * t := by
    have cont : ContinuousOn (fun s => Dq (u s)) (Icc 0 b) :=
      ((gradSq_cont hu).div_const _).sub (total_cont one_pos hu hD hb)
    have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun s => Dq (u s))
      (f' := fun x => (stretching (u x) - Hx (u x)) / (2 * π ^ 2))
      (a := 0) (b := b) (B := fun s => 1 / 20 + 900 * s) (B' := fun _ => 900)
      cont (fun x hx => by
        have d := ((Jacobs.Geometry.Centred.grad_right one_pos hu hD hx).div_const (4 * π ^ 2)).sub
          (Jacobs.Geometry.Centred.total_right one_pos hu hD hx)
        refine d.congr_deriv ?_
        unfold Hx
        have := Real.pi_ne_zero
        field_simp
        ring)
      (by rw [hu.initial, mul_zero, add_zero]; exact hD0)
      (by fun_prop)
      (fun x _ => by
        have d := ((hasDerivWithinAt_id x (Ici x)).const_mul (900:ℝ)).const_add (1 / 20 : ℝ)
        refine d.congr_deriv ?_
        ring)
      (by
        intro x hx hxe
        have xc : x ∈ Icc (0:ℝ) b := ⟨hx.1, hx.2.le⟩
        have Dx : Dq (u x) ≤ 1 / 10 := by rw [hxe]; linarith [hx.2.le.trans hbt]
        have D0 := Dn x xc
        have ex := le_e x xc
        have e0 := (pos x xc).1.le
        have s := stretch_near (cl x xc)
        rw [grad_Dq (u x)] at s
        show (stretching (u x) - Hx (u x)) / (2 * π ^ 2) < 900
        rw [div_lt_iff₀ (by positivity)]
        refine lt_of_le_of_lt s ?_
        obtain ⟨e, he⟩ : ∃ e : ℝ, e = total (u x) := ⟨_, rfl⟩
        obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = Dq (u x) := ⟨_, rfl⟩
        rw [← he, ← hDd]
        rw [← he] at ex e0
        rw [← hDd] at Dx D0
        have eD : e + D ≤ 67 / 10 := by linarith
        have eD0 : 0 ≤ e + D := by linarith
        have a1 : e * (e + D) ≤ 33 / 5 * (67 / 10) := mul_le_mul ex eD eD0 (by norm_num)
        have a2 : (e + D) ^ 2 * D ≤ (67 / 10) ^ 2 * (1 / 10) :=
          mul_le_mul (pow_le_pow_left₀ eD0 eD 2) Dx D0 (by norm_num)
        have a3 : π ^ 2 * ((e + D) ^ 2 * D) ≤ 9.9225 * ((67 / 10) ^ 2 * (1 / 10)) :=
          mul_le_mul pu a2 (mul_nonneg (sq_nonneg _) D0) (by norm_num)
        have key : 24 * (e * (e + D)) + 16 * (π ^ 2 * ((e + D) ^ 2 * D)) < 1800 := by
          norm_num at a1 a3 ⊢
          linarith
        have m := mul_lt_mul_of_pos_left key p2
        calc 6 * e * (4 * π ^ 2 * (e + D)) + (4 * π ^ 2 * (e + D)) ^ 2 * D
            = π ^ 2 * (24 * (e * (e + D)) + 16 * (π ^ 2 * ((e + D) ^ 2 * D))) := by ring
          _ < π ^ 2 * 1800 := m
          _ = 900 * (2 * π ^ 2) := by ring)
    exact key
  have Dle : ∀ t ∈ Icc (0:ℝ) b, Dq (u t) ≤ 1 / 10 := fun t ht =>
    (boot ht).trans (by linarith [ht.2.trans hbt])
  have Gle : ∀ t ∈ Icc (0:ℝ) b, gradSq (u t) ≤ 266 := by
    intro t ht
    rw [grad_Dq (u t)]
    have s : total (u t) + Dq (u t) ≤ 67 / 10 := by linarith [le_e t ht, Dle t ht]
    have s0 : 0 ≤ total (u t) + Dq (u t) := add_nonneg (pos t ht).1.le (Dn t ht)
    have m := mul_le_mul pu s s0 (by norm_num : (0:ℝ) ≤ 9.9225)
    norm_num at m
    nlinarith [m]
  have eml : MonotoneOn (fun s => total (u s) + 540 * s) (Icc 0 b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
      ((total_cont one_pos hu hD hb).add (by fun_prop))
      (f' := fun x => -(2 * 1 * gradSq (u x)) + 540) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢
      have d := (total_deriv one_pos hu hD hx).add ((hasDerivAt_id x).const_mul (540:ℝ))
      refine (d.congr_deriv ?_).hasDerivWithinAt
      ring
    · rw [interior_Icc] at hx
      have g := Gle x (Ioo_subset_Icc_self hx)
      linarith
  have ge_e : ∀ t ∈ Icc (0:ℝ) b, 129 / 20 ≤ total (u t) := by
    intro t ht
    have m := eml (left_mem_Icc.2 hb) ht ht.1
    simp only [hu.initial, mul_zero, add_zero] at m
    have := ht.2.trans hbt
    linarith
  have jm : MonotoneOn (fun s => Jq (u s) - Pq / 2 * s) (Icc 0 b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
      ((Jq_cont hu hD h0 hb).sub (by fun_prop))
      (f' := fun t => 2 / gradSq (u t) ^ 2 * (2 * total (u t) * gradSq (u t) ^ 3
        - Pq * (total (u t) * stretching (u t) - total (u t) * lapSq (u t) + gradSq (u t) ^ 2)) - Pq / 2)
      (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢
      have d := (Jq_deriv hu hD h0 hx).sub ((hasDerivAt_id x).const_mul (Pq / 2))
      refine (d.congr_deriv ?_).hasDerivWithinAt
      ring
    · rw [interior_Icc] at hx
      have xc := Ioo_subset_Icc_self hx
      have p := pos x xc
      have s := stretch_near (cl x xc)
      have D0 := Dn x xc
      have Dx := Dle x xc
      have ex := le_e x xc
      have ex2 := ge_e x xc
      have eG := grad_Dq (u x)
      have eH : lapSq (u x) = Hx (u x) + 4 * π ^ 2 * gradSq (u x) := by unfold Hx; ring
      obtain ⟨e, he⟩ : ∃ e : ℝ, e = total (u x) := ⟨_, rfl⟩
      obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = Dq (u x) := ⟨_, rfl⟩
      obtain ⟨G, hG⟩ : ∃ G : ℝ, G = gradSq (u x) := ⟨_, rfl⟩
      obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Hx (u x) := ⟨_, rfl⟩
      obtain ⟨S, hS⟩ : ∃ S : ℝ, S = stretching (u x) := ⟨_, rfl⟩
      rw [← he, ← hDd, ← hG] at eG
      rw [← hX, ← hG] at eH
      rw [← he, ← hDd, ← hG, ← hX, ← hS] at s
      rw [← hDd] at D0 Dx
      rw [← he] at ex ex2
      have G0 : 0 < G := by rw [hG]; exact p.2
      rw [← he, ← hG, ← hS, eH]
      have e0 : 0 < e := by linarith
      have P0 := Pq_pos
      have h3 : 39 / 20 * Pq ≤ 2 * e * G := by
        have a : (129 / 20 : ℝ) ^ 2 ≤ e * (e + D) := by
          rw [sq]; exact mul_le_mul ex2 (by linarith) (by norm_num) e0.le
        have m := mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 8 * π ^ 2 by positivity)
        have l : 39 / 20 * Pq ≤ 8 * π ^ 2 * (129 / 20) ^ 2 := by
          unfold Pq; nlinarith [p2]
        refine l.trans (m.trans_eq ?_)
        rw [eG]; ring
      have Ge : 4 * π ^ 2 * e ≤ G := by
        rw [eG]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h1 : 6 * e ^ 2 ≤ G * (3 * e / (2 * π ^ 2)) := by
        have m := mul_le_mul_of_nonneg_right Ge (show 0 ≤ 3 * e / (2 * π ^ 2) by positivity)
        refine le_trans (le_of_eq ?_) m
        have := Real.pi_ne_zero
        field_simp
        ring
      have h2 : 4 * π ^ 2 * D ≤ G * (D / e) := by
        have m := mul_le_mul_of_nonneg_right Ge (div_nonneg D0 e0.le)
        refine le_trans (le_of_eq ?_) m
        have := e0.ne'
        field_simp
      have h4 : 3 * e / (2 * π ^ 2) + e * D + D / e ≤ 17 / 10 := by
        have a : 3 * e / (2 * π ^ 2) ≤ 101 / 100 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith [pl, ex]
        have b : e * D ≤ 33 / 5 * (1 / 10) := mul_le_mul ex Dx D0 (by norm_num)
        have c : D / e ≤ 1 / 50 := by
          rw [div_le_iff₀ e0]; linarith
        linarith
      have big : Pq * G ^ 2 / 4 ≤ 2 * e * G ^ 3 - Pq * (e * S - e * (X + 4 * π ^ 2 * G) + G ^ 2) := by
        have id1 : e * S - e * (X + 4 * π ^ 2 * G) + G ^ 2 = e * (S - X) + 4 * π ^ 2 * G * D := by
          have q : G ^ 2 = G * (4 * π ^ 2 * (e + D)) := by rw [sq, ← eG]
          rw [q]; ring
        rw [id1]
        have u1 : e * (S - X) + 4 * π ^ 2 * G * D
            ≤ G * (6 * e ^ 2 + e * D * G + 4 * π ^ 2 * D) := by
          have m := mul_le_mul_of_nonneg_left s e0.le
          have id2 : e * (6 * e * G + G ^ 2 * D) + 4 * π ^ 2 * G * D
              = G * (6 * e ^ 2 + e * D * G + 4 * π ^ 2 * D) := by ring
          linarith
        have u2 : 6 * e ^ 2 + e * D * G + 4 * π ^ 2 * D ≤ G * (17 / 10) := by
          have m := mul_le_mul_of_nonneg_left h4 G0.le
          have id3 : G * (3 * e / (2 * π ^ 2) + e * D + D / e)
              = G * (3 * e / (2 * π ^ 2)) + e * D * G + G * (D / e) := by ring
          linarith
        have u3 := u1.trans (mul_le_mul_of_nonneg_left u2 G0.le)
        have u4 := mul_le_mul_of_nonneg_left u3 P0.le
        have u5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg G)
        have id4 : 2 * e * G * G ^ 2 = 2 * e * G ^ 3 := by ring
        have id5 : Pq * (G * (G * (17 / 10))) = 17 / 10 * Pq * G ^ 2 := by ring
        have id6 : 39 / 20 * Pq * G ^ 2 - 17 / 10 * Pq * G ^ 2 = Pq * G ^ 2 / 4 := by ring
        linarith
      have m := mul_le_mul_of_nonneg_left big (show 0 ≤ 2 / G ^ 2 by positivity)
      have id7 : 2 / G ^ 2 * (Pq * G ^ 2 / 4) = Pq / 2 := by
        have := G0.ne'
        field_simp
        ring
      linarith
  intro t ht
  refine ⟨Dle t ht, ge_e t ht, le_e t ht, ?_⟩
  have m := jm (left_mem_Icc.2 hb) ht ht.1
  simp only [hu.initial, mul_zero, sub_zero] at m
  linarith

lemma J_step : (1:ℝ) / 25 + 1 / 3200 ≤ Pq / 2 * (1 / 20000) := by
  unfold Pq; nlinarith [pi_sq_lo]

theorem near_shell_global (hD : Data u₀) (hD0 : Dq u₀ ≤ 1 / 20) (hJ : -(1 / 25) ≤ Jq u₀) :
    ∃ V : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ V := by
  by_cases hin : total u₀ * gradSq u₀ ≤ Jacobs.Geometry.Centred.P1 1
  · exact Jacobs.Geometry.Centred.global_meanzero hD hin
  have out : Pq < total u₀ * gradSq u₀ := by rw [← P1_eq]; exact not_le.1 hin
  have P0 := Pq_pos
  have e0n := Jacobs.Geometry.Endpoint.total_nonneg' u₀
  have h0 : 0 < total u₀ := by
    refine lt_of_le_of_ne e0n fun z => ?_
    rw [← z, zero_mul] at out
    linarith
  have G0 : 0 < gradSq u₀ := pos_of_mul_pos_right (P0.trans out) h0.le
  have Dn : 0 ≤ Dq u₀ := Dq_nn (hD.smooth 2) hD.mean
  have eG := grad_Dq u₀
  have p2 : (0:ℝ) < π ^ 2 := by positivity
  have prodv : 128 / 3 < total u₀ * (total u₀ + Dq u₀) := by
    have a : (4 * π ^ 2) * (128 / 3) < (4 * π ^ 2) * (total u₀ * (total u₀ + Dq u₀)) := by
      have l : (4 * π ^ 2) * (128 / 3) = Pq := by unfold Pq; ring
      have r : (4 * π ^ 2) * (total u₀ * (total u₀ + Dq u₀)) = total u₀ * gradSq u₀ := by rw [eG]; ring
      rw [l, r]; exact out
    exact lt_of_mul_lt_mul_left a (by positivity)
  have he0 : 13 / 2 ≤ total u₀ := by
    by_contra c
    have c' := (not_le.1 c).le
    have m : total u₀ * (total u₀ + Dq u₀) ≤ 13 / 2 * (13 / 2 + 1 / 20) :=
      mul_le_mul c' (by linarith) (by linarith) (by norm_num)
    norm_num at m
    linarith
  have he1 : total u₀ ≤ 33 / 5 := by
    have a : Pq * total u₀ / gradSq u₀ ≤ 128 / 3 := by
      rw [div_le_iff₀ G0, eG]
      have m := mul_le_mul_of_nonneg_left (show total u₀ ≤ total u₀ + Dq u₀ by linarith)
        (show (0:ℝ) ≤ Pq by linarith)
      refine m.trans_eq ?_
      unfold Pq; ring
    unfold Jq at hJ
    have b : total u₀ ^ 2 ≤ (33 / 5) ^ 2 := by norm_num; linarith
    exact (pow_le_pow_iff_left₀ h0.le (by norm_num) two_ne_zero).1 b
  obtain ⟨Tstar, V, hmax⟩ :=
    OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos u₀ (hD.smooth 2) hD.div
  refine ⟨V, fun T hT => ?_⟩
  by_cases htop : Tstar = ⊤
  · exact hmax.mild T hT (htop ▸ ENNReal.ofReal_lt_top)
  exfalso
  have hL : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  have mild : ∀ s : ℝ, 0 ≤ s → s < Tstar.toReal → MildSolution 2 1 s u₀ V := fun s hs hlt =>
    hmax.mild s hs ((ENNReal.ofReal_lt_iff_lt_toReal hs htop).2 hlt)
  have long : 1 / 20000 < Tstar.toReal := by
    by_contra c
    have c' := not_lt.1 c
    obtain ⟨t0, ht0, ht0L, big⟩ := Jacobs.Geometry.Agmon.lifespan_grad_top hD h0 hmax htop 300
    obtain ⟨t, ha, hb⟩ := exists_between ht0L
    have t00 : 0 ≤ t := ht0.trans ha.le
    have w := window (mild t t00 hb) hD hD0 he0 he1 t00 (hb.le.trans c') t ⟨t00, le_rfl⟩
    have g := big t ha.le hb
    rw [grad_Dq (V t)] at g
    have s : total (V t) + Dq (V t) ≤ 67 / 10 := by linarith [w.1, w.2.2.1]
    have s0 : 0 ≤ total (V t) + Dq (V t) := by
      have c2 := cls_along one_pos (mild t t00 hb) hD ⟨t00, le_rfl⟩
      exact add_nonneg (Jacobs.Geometry.Endpoint.total_nonneg' _) (Dq_nn c2.h2 c2.mean)
    have m := mul_le_mul pi_sq_hi s s0 (by norm_num : (0:ℝ) ≤ 9.9225)
    norm_num at m
    nlinarith [m, g]
  have u1 := mild (1 / 20000) (by norm_num) long
  have w := window u1 hD hD0 he0 he1 (by norm_num) le_rfl (1 / 20000) ⟨by norm_num, le_rfl⟩
  have Jpos : 0 < Jq (V (1 / 20000)) := by
    have := J_step
    linarith [w.2.2.2]
  have floor := Jacobs.Geometry.Centred.product_floor hD h0 hmax htop (by norm_num : (0:ℝ) ≤ 1 / 20000) long
  rw [P1_eq] at floor
  have p := Jacobs.Geometry.Centred.pos_along one_pos u1 hD h0 (⟨by norm_num, le_rfl⟩ : (1/20000 : ℝ) ∈ Icc (0:ℝ) (1/20000))
  unfold Jq at Jpos
  rw [sub_pos, lt_div_iff₀ p.2] at Jpos
  have := mul_lt_mul_of_pos_left floor p.1
  nlinarith [this, Jpos]

lemma norm_data (hD : Data u₀) :
    hsNormSq 1 u₀ = 2 * total u₀ + Dq u₀ := by
  rw [Jacobs.Geometry.Levels.h1_split (hD.smooth 1)]
  unfold Dq
  ring

lemma product_norm (hD : Data u₀) :
    total u₀ * gradSq u₀ = π ^ 2 * ((hsNormSq 1 u₀) ^ 2 - Dq u₀ ^ 2) := by
  rw [norm_data hD, grad_Dq u₀]; ring

lemma complement_norm (hD : Data u₀) : hsNormSq 1 (tail u₀) ≤ 3 * Dq u₀ := by
  have h2 := hD.smooth 2
  rw [Jacobs.Geometry.Levels.h1_split
    (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (inHs_tail h2) : InHs 1 (tail u₀))]
  have a := tail_total h2 hD.mean
  have b := tail_grad h2 hD.mean
  have c : gradSq (tail u₀) / (4 * π ^ 2) ≤ 2 * Dq u₀ := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

lemma near_data (hD : Data u₀) {δ : ℝ} (out : Pq < total u₀ * gradSq u₀)
    (h : (hsNormSq 1 u₀) ^ 2 ≤ 512 / 3 + δ) :
    Dq u₀ ^ 2 ≤ δ ∧ -(δ / 4) ≤ Jq u₀ := by
  have P0 := Pq_pos
  have p2 : (0:ℝ) < π ^ 2 := by positivity
  have Dn : 0 ≤ Dq u₀ := Dq_nn (hD.smooth 2) hD.mean
  have e0n := Jacobs.Geometry.Endpoint.total_nonneg' u₀
  have h0 : 0 < total u₀ := by
    refine lt_of_le_of_ne e0n fun z => ?_
    rw [← z, zero_mul] at out
    linarith
  have G0 : 0 < gradSq u₀ := pos_of_mul_pos_right (P0.trans out) h0.le
  have pn := product_norm hD
  have big : 512 / 3 < (hsNormSq 1 u₀) ^ 2 - Dq u₀ ^ 2 := by
    have a : π ^ 2 * (512 / 3) < π ^ 2 * ((hsNormSq 1 u₀) ^ 2 - Dq u₀ ^ 2) := by
      have l : π ^ 2 * (512 / 3) = Pq := by unfold Pq; ring
      rw [l, ← pn]; exact out
    exact lt_of_mul_lt_mul_left a p2.le
  refine ⟨by linarith, ?_⟩
  have eG := grad_Dq u₀
  have eg0 : 0 < total u₀ + Dq u₀ := by linarith
  have J1 : Jq u₀ = total u₀ / (total u₀ + Dq u₀) * (128 / 3 - total u₀ * (total u₀ + Dq u₀)) := by
    unfold Jq Pq
    rw [eG]
    have := eg0.ne'
    have := Real.pi_ne_zero
    field_simp
    ring
  have am : total u₀ * (total u₀ + Dq u₀) ≤ 128 / 3 + δ / 4 := by
    have n := norm_data hD
    have a : 4 * (total u₀ * (total u₀ + Dq u₀)) ≤ (hsNormSq 1 u₀) ^ 2 := by
      rw [n]; nlinarith [sq_nonneg (Dq u₀)]
    linarith
  have d0 : 0 ≤ δ / 4 := by
    have : (0:ℝ) ≤ δ := by nlinarith [sq_nonneg (Dq u₀)]
    linarith
  have r0 : 0 ≤ total u₀ / (total u₀ + Dq u₀) := div_nonneg e0n eg0.le
  have r1 : total u₀ / (total u₀ + Dq u₀) ≤ 1 := by
    rw [div_le_one eg0]; linarith
  rw [J1]
  have m := mul_le_mul_of_nonneg_left (show -(δ / 4) ≤ 128 / 3 - total u₀ * (total u₀ + Dq u₀) by linarith) r0
  have m2 := mul_le_mul_of_nonneg_right r1 d0
  nlinarith [m, m2]

theorem ball_global (hD : Data u₀) (h : (hsNormSq 1 u₀) ^ 2 ≤ 512 / 3 + 1 / 400) :
    ∃ V : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ V := by
  by_cases hin : total u₀ * gradSq u₀ ≤ Jacobs.Geometry.Centred.P1 1
  · exact Jacobs.Geometry.Centred.global_meanzero hD hin
  have out : Pq < total u₀ * gradSq u₀ := by rw [← P1_eq]; exact not_le.1 hin
  obtain ⟨a, b⟩ := near_data hD out h
  have Dn : 0 ≤ Dq u₀ := Dq_nn (hD.smooth 2) hD.mean
  refine near_shell_global hD ?_ (le_trans (by norm_num) b)
  exact (pow_le_pow_iff_left₀ Dn (by norm_num) two_ne_zero).1 (a.trans (by norm_num))

theorem singular_floor {a : Field} (D : Data a) (ha : Jacobs.Geometry.Least.Singular a) :
    512 / 3 + 1 / 400 < (hsNormSq 1 a) ^ 2 := by
  by_contra c
  exact ha.2 (ball_global D (not_lt.1 c))

theorem uniform_beyond (hD : Data u₀) (hT : 0 ≤ T) (hu : MildSolution 2 1 T u₀ u)
    (h : (hsNormSq 1 u₀) ^ 2 ≤ 512 / 3 + 1 / 800) : hsNorm 1 (u T) ≤ 60 := by
  have tl : total (u T) ≤ total u₀ := by
    have en := energy_along one_pos hu hD ⟨hT, le_rfl⟩
    have nn : 0 ≤ ∫ τ in (0:ℝ)..T, gradSq (u τ) :=
      intervalIntegral.integral_nonneg hT fun _ _ => gradSq_nn _
    linarith
  rcases lt_or_eq_of_le (Jacobs.Geometry.Endpoint.total_nonneg' u₀) with h0 | zero
  swap
  · have z : total (u T) = 0 :=
      le_antisymm (by linarith) (Jacobs.Geometry.Endpoint.total_nonneg' (u T))
    have w : u T = 0 := Jacobs.Geometry.Least.eq_zero_of_total (hu.inHs T ⟨hT, le_rfl⟩) z
    have l : hsNorm 1 (u T) = 0 := by
      rw [w]; unfold hsNorm hsNormSq hsNormSqS; simp
    rw [l]; norm_num
  have pl := pi_sq_lo
  have pu := pi_sq_hi
  have p2 : (0:ℝ) < π ^ 2 := by positivity
  have P0 := Pq_pos
  have Dn : 0 ≤ Dq u₀ := Dq_nn (hD.smooth 2) hD.mean
  have n := norm_data hD
  have n0 : 0 ≤ hsNormSq 1 u₀ := by rw [n]; linarith
  have nle : hsNormSq 1 u₀ ≤ 1307 / 100 :=
    (pow_le_pow_iff_left₀ n0 (by norm_num) two_ne_zero).1 (h.trans (by norm_num))
  have G0le : gradSq u₀ ≤ 519 := by
    rw [grad_Dq u₀]
    have s : total u₀ + Dq u₀ ≤ 1307 / 100 := by linarith
    have s0 : 0 ≤ total u₀ + Dq u₀ := by linarith
    have m := mul_le_mul pu s s0 (by norm_num : (0:ℝ) ≤ 9.9225)
    norm_num at m
    nlinarith [m]
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT⟩
  have tT : T ∈ Icc (0:ℝ) T := ⟨hT, le_rfl⟩
  have u00 := hu.initial
  have G : gradSq (u T) ≤ 140000 := by
    by_cases c1 : total u₀ * gradSq u₀ ≤ 2 / 3 * Pq
    · have a := grad_after_two_thirds hu hD h0 hT z0 (by rw [u00]; exact c1) T tT
      rw [u00] at a
      linarith
    have c1' := (not_le.1 c1).le
    by_cases c2 : total u₀ * gradSq u₀ ≤ (1 - 1 / 200000) * Pq
    · obtain ⟨x, hx⟩ : ∃ x : ℝ, x = total u₀ * gradSq u₀ / Pq := ⟨_, rfl⟩
      have x23 : 2 / 3 ≤ x := by rw [hx, le_div_iff₀ P0]; exact c1'
      have xhi : x ≤ 1 - 1 / 200000 := by rw [hx, div_le_iff₀ P0]; exact c2
      have eq : total u₀ * gradSq u₀ = x * Pq := by rw [hx, div_mul_cancel₀ _ P0.ne']
      have x1 : x < 1 := lt_of_le_of_lt xhi (by norm_num)
      have a := growth_bound hu hD h0 hT z0 (x := x) (by rw [u00]; exact eq) (by linarith) x1 T tT
      rw [u00] at a
      have w : (1 / 448 : ℝ) ^ 2 ≤ x * (1 - x) := by
        have m := mul_le_mul x23 (show (1:ℝ) / 200000 ≤ 1 - x by linarith) (by norm_num) (by linarith)
        refine le_trans ?_ (show (1 - 1 / 200000 : ℝ) * (1 / 200000) ≤ x * (1 - x) from ?_)
        · norm_num
        nlinarith [mul_nonneg (sub_nonneg.2 xhi) (show 0 ≤ x - 1 / 200000 by linarith)]
      have r : (1 / 448 : ℝ) ≤ Real.sqrt (x * (1 - x)) := Real.le_sqrt_of_sq_le w
      have r0 : 0 < Real.sqrt (x * (1 - x)) := lt_of_lt_of_le (by norm_num) r
      refine a.trans ?_
      rw [div_le_iff₀ r0]
      have m := mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 140000)
      have g0 := gradSq_nn u₀
      linarith
    have c2' := (not_le.1 c2).le
    have eG := grad_Dq u₀
    have low : 512 / 3 * (1 - 1 / 200000) ≤ (hsNormSq 1 u₀) ^ 2 - Dq u₀ ^ 2 := by
      have a : π ^ 2 * (512 / 3 * (1 - 1 / 200000)) ≤ π ^ 2 * ((hsNormSq 1 u₀) ^ 2 - Dq u₀ ^ 2) := by
        have l : π ^ 2 * (512 / 3 * (1 - 1 / 200000)) = (1 - 1 / 200000) * Pq := by unfold Pq; ring
        rw [l, ← product_norm hD]; exact c2'
      exact le_of_mul_le_mul_left a p2
    have D20 : Dq u₀ ≤ 1 / 20 := by
      have a : Dq u₀ ^ 2 ≤ (1 / 20) ^ 2 := by norm_num at low h ⊢; linarith
      exact (pow_le_pow_iff_left₀ Dn (by norm_num) two_ne_zero).1 a
    have prodlo : 128 / 3 * (1 - 1 / 200000) ≤ total u₀ * (total u₀ + Dq u₀) := by
      have a : 4 * (total u₀ * (total u₀ + Dq u₀)) = (hsNormSq 1 u₀) ^ 2 - Dq u₀ ^ 2 := by rw [n]; ring
      linarith
    have prodhi : total u₀ * (total u₀ + Dq u₀) ≤ 128 / 3 + 1 / 3200 := by
      have a : 4 * (total u₀ * (total u₀ + Dq u₀)) ≤ (hsNormSq 1 u₀) ^ 2 := by
        rw [n]; nlinarith [sq_nonneg (Dq u₀)]
      linarith
    have he0 : 13 / 2 ≤ total u₀ := by
      by_contra c
      have c' := (not_le.1 c).le
      have m : total u₀ * (total u₀ + Dq u₀) ≤ 13 / 2 * (13 / 2 + 1 / 20) :=
        mul_le_mul c' (by linarith) (by linarith) (by norm_num)
      norm_num at m prodlo
      linarith
    have he1 : total u₀ ≤ 33 / 5 := by
      have a : total u₀ ^ 2 ≤ (33 / 5) ^ 2 := by
        have b : total u₀ ^ 2 ≤ total u₀ * (total u₀ + Dq u₀) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) h0.le
        norm_num at prodhi ⊢
        linarith
      exact (pow_le_pow_iff_left₀ h0.le (by norm_num) two_ne_zero).1 a
    have J0 : -(1 / 3200) ≤ Jq u₀ := by
      have eg0 : 0 < total u₀ + Dq u₀ := by linarith
      have J1 : Jq u₀ = total u₀ / (total u₀ + Dq u₀) * (128 / 3 - total u₀ * (total u₀ + Dq u₀)) := by
        unfold Jq Pq
        rw [eG]
        have := eg0.ne'
        have := Real.pi_ne_zero
        field_simp
        ring
      have r0 : 0 ≤ total u₀ / (total u₀ + Dq u₀) := div_nonneg h0.le eg0.le
      have r1 : total u₀ / (total u₀ + Dq u₀) ≤ 1 := by rw [div_le_one eg0]; linarith
      rw [J1]
      have m := mul_le_mul_of_nonneg_left
        (show -(1 / 3200 : ℝ) ≤ 128 / 3 - total u₀ * (total u₀ + Dq u₀) by linarith) r0
      have m2 := mul_le_mul_of_nonneg_right r1 (by norm_num : (0:ℝ) ≤ 1 / 3200)
      nlinarith [m, m2]
    by_cases short : T ≤ 1 / 20000
    · have w := window hu hD D20 he0 he1 hT short T tT
      rw [grad_Dq (u T)]
      have s : total (u T) + Dq (u T) ≤ 67 / 10 := by linarith [w.1, w.2.2.1]
      have c3 := cls_along one_pos hu hD tT
      have s0 : 0 ≤ total (u T) + Dq (u T) :=
        add_nonneg (Jacobs.Geometry.Endpoint.total_nonneg' _) (Dq_nn c3.h2 c3.mean)
      have m := mul_le_mul pu s s0 (by norm_num : (0:ℝ) ≤ 9.9225)
      norm_num at m
      nlinarith [m]
    have long : 1 / 20000 ≤ T := (not_le.1 short).le
    have u1 := mild_horizon hu long
    have w := window u1 hD D20 he0 he1 (by norm_num) le_rfl (1 / 20000) ⟨by norm_num, le_rfl⟩
    have J1 : 1 / 25 ≤ Jq (u (1 / 20000)) := by
      have := J_step
      linarith [w.2.2.2]
    have a := grad_of_Jq hu hD h0 hT (a := 1 / 20000) (j := 1 / 25) ⟨by norm_num, long⟩ (by norm_num) J1
      T ⟨long, le_rfl⟩
    have s : Real.sqrt (1 / 25) = 1 / 5 := by
      rw [show (1:ℝ) / 25 = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [s] at a
    have b : 7 / 12 * Pq / (1 / 5) ≤ 140000 := by unfold Pq; nlinarith [pu]
    exact a.trans b
  have eT := Jacobs.Geometry.Levels.h1_split
    (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (hu.inHs T tT) : InHs 1 (u T))
  have q : gradSq (u T) / (4 * π ^ 2) ≤ 3560 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [G, pl]
  have e13 : total u₀ ≤ 1307 / 100 := by linarith
  unfold hsNorm
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  rw [eT]
  norm_num
  linarith

theorem first_shell_start (hD : Data u₀) (hs : ∀ k, u₀ k ≠ 0 → modeSq k = 1) (hT : 0 < T)
    (hu : MildSolution 2 1 T u₀ u) :
    HasDerivWithinAt (fun s => gradSq (u s)) (-(2 * lapSq u₀)) (Ici 0) 0
      ∧ HasDerivWithinAt (fun s => total (u s) * gradSq (u s)) (-(4 * gradSq u₀ ^ 2)) (Ici 0) 0 := by
  have c : Cls u₀ := ⟨hD.smooth 3, hD.div, hD.real, hD.mean⟩
  have zero : ∀ k, (modeSq k - 1) * modeE u₀ k = 0 := by
    intro k
    by_cases h : u₀ k = 0
    · have : modeE u₀ k = 0 := by unfold modeE; rw [h]; simp
      rw [this, mul_zero]
    · rw [hs k h, sub_self, zero_mul]
  have D0 : Dq u₀ = 0 :=
    (hasSum_D c.h2).unique (hasSum_zero.congr_fun fun k => zero k)
  have X0 : Hx u₀ = 0 :=
    (hasSum_Hx c.h2).unique (hasSum_zero.congr_fun fun k => by rw [H_term_eq, zero k, mul_zero])
  have S0 : stretching u₀ = 0 := by
    have a := shift_pairing c
    rw [X0, mul_zero] at a
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm a (sq_nonneg _))
  have x : (0:ℝ) ∈ Ico (0:ℝ) T := ⟨le_rfl, hT⟩
  have eH : lapSq u₀ = 4 * π ^ 2 * gradSq u₀ := by unfold Hx at X0; linarith
  have eG : gradSq u₀ = 4 * π ^ 2 * total u₀ := by rw [grad_Dq u₀, D0, add_zero]
  refine ⟨?_, ?_⟩
  · have d := Jacobs.Geometry.Centred.grad_right one_pos hu hD x
    rw [hu.initial, S0] at d
    refine d.congr_deriv ?_
    ring
  · have d := Jacobs.Geometry.Centred.prod_right one_pos hu hD x
    rw [hu.initial, S0, eH] at d
    refine d.congr_deriv ?_
    rw [eG]; ring

end Jacobs.Geometry.Discarded

#print axioms Jacobs.Geometry.Discarded.radius_three
#print axioms Jacobs.Geometry.Discarded.radius_norm
#print axioms Jacobs.Geometry.Discarded.Jq_monotone
#print axioms Jacobs.Geometry.Discarded.grad_of_Jq
#print axioms Jacobs.Geometry.Discarded.growth_bound
#print axioms Jacobs.Geometry.Discarded.singular_invariant
#print axioms Jacobs.Geometry.Discarded.near_shell_global
#print axioms Jacobs.Geometry.Discarded.ball_global
#print axioms Jacobs.Geometry.Discarded.singular_floor
#print axioms Jacobs.Geometry.Discarded.uniform_beyond
#print axioms Jacobs.Geometry.Discarded.first_shell_start
#print axioms Jacobs.Geometry.Discarded.product_norm
#print axioms Jacobs.Geometry.Discarded.complement_norm
