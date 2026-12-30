import E37P30_Strain_v3
import E37P31_Identity_v1

set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators Real ENNReal

namespace Jacobs.Geometry.Periodic

open Jacobs.Geometry.Strain (det_bound cs_half)

noncomputable section

lemma integrable_unit (f : ℝ → ℝ) (hf : Continuous f) : Integrable f unit :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

lemma line_per (h h' : ℝ → ℝ) (hd : ∀ t, HasDerivAt h (h' t) t) (hc : Continuous h')
    (per : Function.Periodic h 1) (b : ℝ) :
    |h b| ≤ (∫ t in (0:ℝ)..1, |h t|) + 2⁻¹ * ∫ t in (0:ℝ)..1, |h' t| := by
  have hh : Continuous h := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  set J := ∫ t in (0:ℝ)..1, |h' t| with hJ
  have ftc : ∀ u v : ℝ, ∫ x in u..v, h' x = h v - h u := fun u v =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)
  have ab : ∀ u v : ℝ, u ≤ v → |∫ x in u..v, h' x| ≤ ∫ x in u..v, |h' x| := fun u v uv =>
    intervalIntegral.abs_integral_le_integral_abs uv
  have ia : ∀ u v : ℝ, IntervalIntegrable (fun x => |h' x|) volume u v := fun u v => hc.abs.intervalIntegrable _ _
  have p : h 1 = h 0 := by simpa using per 0
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → |h t - h s| ≤ 2⁻¹ * J := by
    intro s t s0 st t1
    have split : J = (∫ x in (0:ℝ)..s, |h' x|) + (∫ x in s..t, |h' x|) + ∫ x in t..1, |h' x| := by
      rw [intervalIntegral.integral_add_adjacent_intervals (ia _ _) (ia _ _),
        intervalIntegral.integral_add_adjacent_intervals (ia _ _) (ia _ _)]
    have x1 : |h t - h s| ≤ ∫ x in s..t, |h' x| := by
      rw [← ftc s t]; exact ab s t st
    have x2 : |h t - h s| ≤ (∫ x in (0:ℝ)..s, |h' x|) + ∫ x in t..1, |h' x| := by
      have e : h t - h s = -(∫ x in (0:ℝ)..s, h' x) - ∫ x in t..1, h' x := by
        rw [ftc, ftc, p]; ring
      rw [e]
      have := abs_sub (-(∫ x in (0:ℝ)..s, h' x)) (∫ x in t..1, h' x)
      rw [abs_neg] at this
      exact this.trans (add_le_add (ab 0 s s0) (ab t 1 t1))
    linarith
  have b01 : ∀ c ∈ Icc (0:ℝ) 1, |h c| ≤ (∫ t in (0:ℝ)..1, |h t|) + 2⁻¹ * J := by
    intro c hc01
    have pt : ∀ t ∈ Icc (0:ℝ) 1, |h c| ≤ |h t| + 2⁻¹ * J := fun t ht => by
      have d : |h c - h t| ≤ 2⁻¹ * J := by
        rcases le_total t c with h1 | h1
        · exact key t c ht.1 h1 hc01.2
        · rw [abs_sub_comm]; exact key c t hc01.1 h1 ht.2
      have := abs_sub_abs_le_abs_sub (h c) (h t)
      linarith
    have c3 : Continuous fun t => |h t| + 2⁻¹ * J := hh.abs.add continuous_const
    have a1 : IntervalIntegrable (fun t => |h t|) volume 0 1 := hh.abs.intervalIntegrable _ _
    have a2 : IntervalIntegrable (fun _ : ℝ => 2⁻¹ * J) volume 0 1 := intervalIntegrable_const
    have a3 : IntervalIntegrable (fun _ : ℝ => |h c|) volume 0 1 := intervalIntegrable_const
    have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => |h c|) (g := fun t => |h t| + 2⁻¹ * J)
      zero_le_one a3 (c3.intervalIntegrable 0 1) pt
    rw [intervalIntegral.integral_add a1 a2] at this
    simpa using this
  have r : h b = h (Int.fract b) := by
    have := per.sub_int_mul_eq (x := b) ⌊b⌋
    rw [mul_one] at this
    exact this.symm
  rw [r]
  exact b01 _ ⟨Int.fract_nonneg b, (Int.fract_lt_one b).le⟩

lemma line_enn (h h' : ℝ → ℝ) (hd : ∀ t, HasDerivAt h (h' t) t) (hc : Continuous h')
    (per : Function.Periodic h 1) (b : ℝ) :
    ‖h b‖ₑ ≤ ∫⁻ t, (‖h t‖ₑ + 2⁻¹ * ‖h' t‖ₑ) ∂unit := by
  have hh : Continuous h := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have cf : Continuous fun t => |h t| + 2⁻¹ * |h' t| := hh.abs.add (continuous_const.mul hc.abs)
  have e : (fun t => ‖h t‖ₑ + 2⁻¹ * ‖h' t‖ₑ) = fun t => ENNReal.ofReal (|h t| + 2⁻¹ * |h' t|) := by
    funext t
    have two : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos]; norm_num
    rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _)),
      ENNReal.ofReal_mul (by norm_num), ← Real.enorm_eq_ofReal_abs, ← Real.enorm_eq_ofReal_abs, two]
  have tot : ∫⁻ t, ENNReal.ofReal (|h t| + 2⁻¹ * |h' t|) ∂unit
      = ENNReal.ofReal (∫ t in (0:ℝ)..1, (|h t| + 2⁻¹ * |h' t|)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_unit _ cf)
      (Filter.Eventually.of_forall fun t => add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (abs_nonneg _)))).symm
  rw [e, tot, Real.enorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have a1 : IntervalIntegrable (fun t => |h t|) volume 0 1 := hh.abs.intervalIntegrable _ _
  have c2 : Continuous fun t => (2⁻¹:ℝ) * |h' t| := continuous_const.mul hc.abs
  have a2 : IntervalIntegrable (fun t => (2⁻¹:ℝ) * |h' t|) volume 0 1 := c2.intervalIntegrable _ _
  rw [intervalIntegral.integral_add a1 a2, intervalIntegral.integral_const_mul]
  exact line_per h h' hd hc per b

theorem lw (F G1 G2 G3 : R3 → ℝ≥0∞) (mF : Measurable F) (m1 : Measurable G1) (m2 : Measurable G2)
    (m3 : Measurable G3)
    (h1 : ∀ x y z, F (x, y, z) ≤ ∫⁻ t, G1 (t, y, z) ∂unit)
    (h2 : ∀ x y z, F (x, y, z) ≤ ∫⁻ t, G2 (x, t, z) ∂unit)
    (h3 : ∀ x y z, F (x, y, z) ≤ ∫⁻ t, G3 (x, y, t) ∂unit) :
    ∫⁻ p, F p ^ (3/2:ℝ) ∂box ≤ (∫⁻ p, G1 p ∂box) ^ (1/2:ℝ) * (∫⁻ p, G2 p ∂box) ^ (1/2:ℝ)
      * (∫⁻ p, G3 p ∂box) ^ (1/2:ℝ) := by
  set a : ℝ → ℝ → ℝ≥0∞ := fun y z => ∫⁻ x, G1 (x, y, z) ∂unit with ha
  set b : ℝ → ℝ → ℝ≥0∞ := fun x z => ∫⁻ y, G2 (x, y, z) ∂unit with hb
  set c : ℝ → ℝ → ℝ≥0∞ := fun x y => ∫⁻ z, G3 (x, y, z) ∂unit with hc
  have ma : Measurable fun q : ℝ × ℝ => a q.1 q.2 :=
    Measurable.lintegral_prod_left' (f := fun w : ℝ × (ℝ × ℝ) => G1 w) m1
  have mb : Measurable fun q : ℝ × ℝ => b q.1 q.2 := by
    refine Measurable.lintegral_prod_right' (f := fun w : (ℝ × ℝ) × ℝ => G2 (w.1.1, w.2, w.1.2)) ?_
    exact m2.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  have mc : Measurable fun q : ℝ × ℝ => c q.1 q.2 := by
    refine Measurable.lintegral_prod_right' (f := fun w : (ℝ × ℝ) × ℝ => G3 (w.1.1, w.1.2, w.2)) ?_
    exact m3.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have ma_z : ∀ y, Measurable fun z => a y z := fun y => ma.comp measurable_prodMk_left
  have mb_z : ∀ x, Measurable fun z => b x z := fun x => mb.comp measurable_prodMk_left
  have mc_y : ∀ x, Measurable fun y => c x y := fun x => mc.comp measurable_prodMk_left
  have pt : ∀ x y z, F (x, y, z) ^ (3/2:ℝ) ≤ c x y ^ (1/2:ℝ) * (a y z ^ (1/2:ℝ) * b x z ^ (1/2:ℝ)) := by
    intro x y z
    have e : F (x, y, z) ^ (3/2:ℝ) = F (x, y, z) ^ (1/2:ℝ) * (F (x, y, z) ^ (1/2:ℝ) * F (x, y, z) ^ (1/2:ℝ)) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    rw [e]
    exact mul_le_mul' (ENNReal.rpow_le_rpow (h3 x y z) (by norm_num))
      (mul_le_mul' (ENNReal.rpow_le_rpow (h1 x y z) (by norm_num)) (ENNReal.rpow_le_rpow (h2 x y z) (by norm_num)))
  have mg : Measurable fun p : R3 => F p ^ (3/2:ℝ) := mF.pow_const _
  have split : ∫⁻ p, F p ^ (3/2:ℝ) ∂box = ∫⁻ x, ∫⁻ y, ∫⁻ z, F (x, y, z) ^ (3/2:ℝ) ∂unit ∂unit ∂unit := by
    unfold box
    rw [lintegral_prod _ mg.aemeasurable]
    refine lintegral_congr fun x => ?_
    exact lintegral_prod (fun w : ℝ × ℝ => F (x, w) ^ (3/2:ℝ)) (mg.comp measurable_prodMk_left).aemeasurable
  set az : ℝ → ℝ≥0∞ := fun y => ∫⁻ z, a y z ∂unit with haz
  set bz : ℝ → ℝ≥0∞ := fun x => ∫⁻ z, b x z ∂unit with hbz
  set cy : ℝ → ℝ≥0∞ := fun x => ∫⁻ y, c x y ∂unit with hcy
  have maz : Measurable az := ma.lintegral_prod_right'
  have mbz : Measurable bz := mb.lintegral_prod_right'
  have mcy : Measurable cy := mc.lintegral_prod_right'
  have s1 : ∀ x y, ∫⁻ z, F (x, y, z) ^ (3/2:ℝ) ∂unit
      ≤ c x y ^ (1/2:ℝ) * (az y ^ (1/2:ℝ) * bz x ^ (1/2:ℝ)) := by
    intro x y
    refine (lintegral_mono (pt x y)).trans ?_
    have hm : Measurable fun z => a y z ^ (1/2:ℝ) * b x z ^ (1/2:ℝ) := ((ma_z y).pow_const _).mul ((mb_z x).pow_const _)
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul' le_rfl (cs_half _ _ _ (ma_z y) (mb_z x))
  have s2 : ∀ x, ∫⁻ y, ∫⁻ z, F (x, y, z) ^ (3/2:ℝ) ∂unit ∂unit
      ≤ bz x ^ (1/2:ℝ) * (cy x ^ (1/2:ℝ) * (∫⁻ y, az y ∂unit) ^ (1/2:ℝ)) := by
    intro x
    have e : ∀ y, c x y ^ (1/2:ℝ) * (az y ^ (1/2:ℝ) * bz x ^ (1/2:ℝ))
        = bz x ^ (1/2:ℝ) * (c x y ^ (1/2:ℝ) * az y ^ (1/2:ℝ)) := fun y => by ring
    refine (lintegral_mono (s1 x)).trans ?_
    simp_rw [e]
    have hm : Measurable fun y => c x y ^ (1/2:ℝ) * az y ^ (1/2:ℝ) := ((mc_y x).pow_const _).mul (maz.pow_const _)
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul' le_rfl (cs_half _ _ _ (mc_y x) maz)
  have s3 : ∫⁻ x, ∫⁻ y, ∫⁻ z, F (x, y, z) ^ (3/2:ℝ) ∂unit ∂unit ∂unit
      ≤ (∫⁻ y, az y ∂unit) ^ (1/2:ℝ) * ((∫⁻ x, bz x ∂unit) ^ (1/2:ℝ) * (∫⁻ x, cy x ∂unit) ^ (1/2:ℝ)) := by
    have e : ∀ x, bz x ^ (1/2:ℝ) * (cy x ^ (1/2:ℝ) * (∫⁻ y, az y ∂unit) ^ (1/2:ℝ))
        = (∫⁻ y, az y ∂unit) ^ (1/2:ℝ) * (bz x ^ (1/2:ℝ) * cy x ^ (1/2:ℝ)) := fun x => by ring
    refine (lintegral_mono s2).trans ?_
    simp_rw [e]
    have hm : Measurable fun x => bz x ^ (1/2:ℝ) * cy x ^ (1/2:ℝ) := (mbz.pow_const _).mul (mcy.pow_const _)
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul' le_rfl (cs_half _ _ _ mbz mcy)
  have t1 : ∫⁻ y, az y ∂unit = ∫⁻ p, G1 p ∂box := by
    have e : ∫⁻ y, az y ∂unit = ∫⁻ q : ℝ × ℝ, a q.1 q.2 ∂(unit.prod unit) := by
      rw [lintegral_prod _ ma.aemeasurable]
    have f : ∫⁻ p, G1 p ∂box = ∫⁻ q : ℝ × ℝ, ∫⁻ x, G1 (x, q.1, q.2) ∂unit ∂(unit.prod unit) := by
      unfold box
      rw [lintegral_prod_symm' _ m1]
    rw [e, f]
  have t2 : ∫⁻ x, bz x ∂unit = ∫⁻ p, G2 p ∂box := by
    have f : ∫⁻ p, G2 p ∂box = ∫⁻ x, ∫⁻ z, ∫⁻ y, G2 (x, y, z) ∂unit ∂unit ∂unit := by
      unfold box
      rw [lintegral_prod _ m2.aemeasurable]
      refine lintegral_congr fun x => ?_
      exact lintegral_prod_symm' (fun w : ℝ × ℝ => G2 (x, w)) (m2.comp measurable_prodMk_left)
    rw [f]
  have t3 : ∫⁻ x, cy x ∂unit = ∫⁻ p, G3 p ∂box := by
    have f : ∫⁻ p, G3 p ∂box = ∫⁻ x, ∫⁻ y, ∫⁻ z, G3 (x, y, z) ∂unit ∂unit ∂unit := by
      unfold box
      rw [lintegral_prod _ m3.aemeasurable]
      refine lintegral_congr fun x => ?_
      exact lintegral_prod (fun w : ℝ × ℝ => G3 (x, w)) (m3.comp measurable_prodMk_left).aemeasurable
    rw [f]
  rw [split]
  refine s3.trans (le_of_eq ?_)
  rw [t1, t2, t3, mul_assoc]

lemma cs_box (f g : R3 → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ p, f p * g p ∂box) ^ 2 ≤ (∫ p, f p ^ 2 ∂box) * ∫ p, g p ^ 2 ∂box := by
  have i1 : Integrable (fun p => f p ^ 2) box := integrable_box _ (hf.pow 2)
  have i2 : Integrable (fun p => f p * g p) box := integrable_box _ (hf.mul hg)
  have i3 : Integrable (fun p => g p ^ 2) box := integrable_box _ (hg.pow 2)
  have h : ∀ t : ℝ, 0 ≤ (∫ p, g p ^ 2 ∂box) * (t * t) + (-(2 * ∫ p, f p * g p ∂box)) * t
      + ∫ p, f p ^ 2 ∂box := fun t => by
    have e : (fun p => (f p - t * g p) ^ 2) = fun p => (f p ^ 2 - (2 * t) * (f p * g p)) + t ^ 2 * g p ^ 2 :=
      funext fun p => by ring
    have n : 0 ≤ ∫ p, (f p - t * g p) ^ 2 ∂box := integral_nonneg fun p => sq_nonneg _
    have j1 : Integrable (fun p => f p ^ 2 - (2 * t) * (f p * g p)) box := i1.sub (i2.const_mul _)
    rw [e, integral_add j1 (i3.const_mul _), integral_sub i1 (i2.const_mul _), integral_const_mul,
      integral_const_mul] at n
    linarith
  have d := discrim_le_zero h
  unfold discrim at d
  nlinarith

lemma three_halves (u v l : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (l0 : 0 < l) (l1 : l < 1) :
    (u + v) * √(u + v) ≤ u * √u / √l + v * √v / √(1 - l) := by
  have m0 : 0 < 1 - l := by linarith
  have m1 : u / l ∈ Ici (0:ℝ) := mem_Ici.2 (div_nonneg hu l0.le)
  have m2 : v / (1 - l) ∈ Ici (0:ℝ) := mem_Ici.2 (div_nonneg hv m0.le)
  have s1 : l + (1 - l) = 1 := by ring
  have h := (convexOn_rpow (by norm_num : (1:ℝ) ≤ 3/2)).2 m1 m2 l0.le m0.le s1
  simp only [smul_eq_mul] at h
  have e : l * (u / l) + (1 - l) * (v / (1 - l)) = u + v := by
    field_simp
  rw [e] at h
  have r : ∀ z : ℝ, 0 ≤ z → z ^ (3/2:ℝ) = z * √z := fun z hz => by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add' hz (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
  have s : ∀ c z : ℝ, 0 < c → 0 ≤ z → c * ((z / c) * √(z / c)) = z * √z / √c := fun c z hc hz => by
    rw [Real.sqrt_div hz]
    have : c ≠ 0 := hc.ne'
    field_simp
  rw [r _ (add_nonneg hu hv), r _ (div_nonneg hu l0.le), r _ (div_nonneg hv m0.le), s l u l0 hu,
    s (1 - l) v m0 hv] at h
  exact h

lemma young4 {ν P D y : ℝ} (hν : 0 < ν) (P0 : 0 ≤ P) (D0 : 0 ≤ D) (y0 : 0 ≤ y)
    (h : y ^ 4 ≤ 4096 / 19683 * P * D ^ 3) : y ≤ 2 * ν * D + 2 * P / (729 * ν ^ 3) := by
  set x : ℝ := √(√D) with hx
  set a : ℝ := √(√(4096 / 19683 * P)) with ha
  have root : ∀ z : ℝ, 0 ≤ z → √(√z) ^ 4 = z := fun z hz => by
    rw [show √(√z) ^ 4 = (√(√z) ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hz]
  have x4 : x ^ 4 = D := root _ D0
  have a4 : a ^ 4 = 4096 / 19683 * P := root _ (mul_nonneg (by norm_num) P0)
  have x0 : 0 ≤ x := Real.sqrt_nonneg _
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have le : y ≤ a * x ^ 3 := by
    have h' : y ^ 4 ≤ (a * x ^ 3) ^ 4 := by
      rw [mul_pow a, a4, show (x ^ 3) ^ 4 = (x ^ 4) ^ 3 by ring, x4]
      exact h
    exact (pow_le_pow_iff_left₀ y0 (mul_nonneg a0 (pow_nonneg x0 3)) (by norm_num)).1 h'
  set t : ℝ := 3 * a / (8 * ν) with ht
  have at' : a = 8 * ν * t / 3 := by rw [ht]; field_simp
  have young : a * x ^ 3 ≤ 2 * ν * x ^ 4 + 2 / 3 * ν * t ^ 4 := by
    have t0 : 0 ≤ t := by rw [ht]; positivity
    have h : 0 ≤ (x - t) ^ 2 * (3 * x ^ 2 + 2 * t * x + t ^ 2) := mul_nonneg (sq_nonneg _) (by positivity)
    rw [at']
    nlinarith [mul_nonneg hν.le h]
  have val : 2 / 3 * ν * t ^ 4 = 2 * P / (729 * ν ^ 3) := by
    have e : t ^ 4 = 81 * a ^ 4 / (4096 * ν ^ 4) := by rw [ht]; field_simp; ring
    rw [e, a4]
    field_simp
    ring
  rw [← x4]
  linarith

structure Per3 where
  S : Fin 3 → Fin 3 → R3 → ℝ
  DS : Fin 3 → Fin 3 → Fin 3 → R3 → ℝ
  cS : ∀ i j, Continuous (S i j)
  cD : ∀ v i j, Continuous (DS v i j)
  d1 : ∀ i j x y z, HasDerivAt (fun t => S i j (t, y, z)) (DS 0 i j (x, y, z)) x
  d2 : ∀ i j x y z, HasDerivAt (fun t => S i j (x, t, z)) (DS 1 i j (x, y, z)) y
  d3 : ∀ i j x y z, HasDerivAt (fun t => S i j (x, y, t)) (DS 2 i j (x, y, z)) z
  p1 : ∀ i j y z, Function.Periodic (fun t => S i j (t, y, z)) 1
  p2 : ∀ i j x z, Function.Periodic (fun t => S i j (x, t, z)) 1
  p3 : ∀ i j x y, Function.Periodic (fun t => S i j (x, y, t)) 1
  symm : ∀ p i j, S j i p = S i j p
  trace : ∀ p, ∑ i, S i i p = 0

namespace Per3

variable (F : Per3)

def n2 (p : R3) : ℝ := ∑ i, ∑ j, F.S i j p ^ 2
def mv (v : Fin 3) (p : R3) : ℝ := ∑ i, ∑ j, F.DS v i j p ^ 2
def det (p : R3) : ℝ := (Matrix.of fun i j => F.S i j p).det
def E : ℝ := ∫ p, F.n2 p ∂box
def M (v : Fin 3) : ℝ := ∫ p, F.mv v p ∂box
def D : ℝ := ∑ v, F.M v
def gD (v : Fin 3) (p : R3) : ℝ := 4 * F.n2 p * ∑ i, ∑ j, F.S i j p * F.DS v i j p

lemma n2_nn (p : R3) : 0 ≤ F.n2 p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma mv_nn (v : Fin 3) (p : R3) : 0 ≤ F.mv v p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma E_nn : 0 ≤ F.E := integral_nonneg F.n2_nn
lemma M_nn (v : Fin 3) : 0 ≤ F.M v := integral_nonneg (F.mv_nn v)
lemma D_nn : 0 ≤ F.D := Finset.sum_nonneg fun v _ => F.M_nn v

lemma n2_cont : Continuous F.n2 :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (F.cS i j).pow 2
lemma mv_cont (v : Fin 3) : Continuous (F.mv v) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (F.cD v i j).pow 2
lemma gD_cont (v : Fin 3) : Continuous (F.gD v) :=
  (continuous_const.mul F.n2_cont).mul
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (F.cS i j).mul (F.cD v i j))

lemma deriv_g (v : Fin 3) (c : ℝ → R3) (x : ℝ)
    (h : ∀ i j, HasDerivAt (fun t => F.S i j (c t)) (F.DS v i j (c x)) x) :
    HasDerivAt (fun t => F.n2 (c t) ^ 2) (F.gD v (c x)) x := by
  have h2 : HasDerivAt (fun t => F.n2 (c t)) (∑ i, ∑ j, 2 * F.S i j (c x) * F.DS v i j (c x)) x := by
    unfold n2
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    refine ((h i j).pow 2).congr_deriv ?_
    push_cast; ring
  refine (h2.pow 2).congr_deriv ?_
  unfold gD
  simp only [Fin.sum_univ_three]
  push_cast; ring

theorem sobolev : ∫ p, F.n2 p ^ 3 ∂box ≤ (√F.E + 2 * √(F.D / 3)) ^ 6 := by
  set g : R3 → ℝ := fun p => F.n2 p ^ 2 with hg
  have gc : Continuous g := F.n2_cont.pow 2
  have g0 : ∀ p, 0 ≤ g p := fun p => sq_nonneg _
  set X : ℝ := ∫ p, F.n2 p ^ 3 ∂box with hX
  have X0 : 0 ≤ X := integral_nonneg fun p => pow_nonneg (F.n2_nn p) 3
  set G : Fin 3 → R3 → ℝ≥0∞ := fun v p => ‖g p‖ₑ + 2⁻¹ * ‖F.gD v p‖ₑ with hG
  have mG : ∀ v, Measurable (G v) := fun v =>
    gc.measurable.enorm.add ((F.gD_cont v).measurable.enorm.const_mul _)
  have per_g1 : ∀ y z, Function.Periodic (fun t => g (t, y, z)) 1 := fun y z t => by
    have h : ∀ i j, F.S i j (t + 1, y, z) = F.S i j (t, y, z) := fun i j => F.p1 i j y z t
    simp only [hg, n2, h]
  have per_g2 : ∀ x z, Function.Periodic (fun t => g (x, t, z)) 1 := fun x z t => by
    have h : ∀ i j, F.S i j (x, t + 1, z) = F.S i j (x, t, z) := fun i j => F.p2 i j x z t
    simp only [hg, n2, h]
  have per_g3 : ∀ x y, Function.Periodic (fun t => g (x, y, t)) 1 := fun x y t => by
    have h : ∀ i j, F.S i j (x, y, t + 1) = F.S i j (x, y, t) := fun i j => F.p3 i j x y t
    simp only [hg, n2, h]
  have gn := lw (fun p => ‖g p‖ₑ) (G 0) (G 1) (G 2) gc.measurable.enorm (mG 0) (mG 1) (mG 2)
    (fun x y z => line_enn (fun t => g (t, y, z)) (fun t => F.gD 0 (t, y, z))
      (fun t => F.deriv_g 0 (fun s => (s, y, z)) t fun i j => F.d1 i j t y z)
      ((F.gD_cont 0).comp (continuous_id.prodMk continuous_const)) (per_g1 y z) x)
    (fun x y z => line_enn (fun t => g (x, t, z)) (fun t => F.gD 1 (x, t, z))
      (fun t => F.deriv_g 1 (fun s => (x, s, z)) t fun i j => F.d2 i j x t z)
      ((F.gD_cont 1).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))) (per_g2 x z) y)
    (fun x y z => line_enn (fun t => g (x, y, t)) (fun t => F.gD 2 (x, y, t))
      (fun t => F.deriv_g 2 (fun s => (x, y, s)) t fun i j => F.d3 i j x y t)
      ((F.gD_cont 2).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))) (per_g3 x y) z)
  have lhs : ∫⁻ p, ‖g p‖ₑ ^ (3/2:ℝ) ∂box = ENNReal.ofReal X := by
    have e : ∀ p, ‖g p‖ₑ ^ (3/2:ℝ) = ENNReal.ofReal (F.n2 p ^ 3) := fun p => by
      rw [Real.enorm_of_nonneg (g0 p), ENNReal.ofReal_rpow_of_nonneg (g0 p) (by norm_num)]
      have h0 := F.n2_nn p
      congr 1
      simp only [hg]
      rw [← Real.rpow_two, ← Real.rpow_mul h0, show (2:ℝ) * (3/2) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    simp_rw [e]
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_box _ (F.n2_cont.pow 3))
      (Filter.Eventually.of_forall fun p => pow_nonneg (F.n2_nn p) 3)).symm
  set A : Fin 3 → ℝ := fun v => (∫ p, g p ∂box) + 2⁻¹ * ∫ p, |F.gD v p| ∂box with hA
  have A0 : ∀ v, 0 ≤ A v := fun v => add_nonneg (integral_nonneg g0)
    (mul_nonneg (by norm_num) (integral_nonneg fun p => abs_nonneg _))
  have rhs : ∀ v, (∫⁻ p, G v p ∂box) ^ (1/2:ℝ) = ENNReal.ofReal (√(A v)) := fun v => by
    have c1 : Continuous fun p => g p + 2⁻¹ * |F.gD v p| := gc.add (continuous_const.mul (F.gD_cont v).abs)
    have n1 : ∀ p, 0 ≤ g p + 2⁻¹ * |F.gD v p| := fun p => add_nonneg (g0 p) (mul_nonneg (by norm_num) (abs_nonneg _))
    have e : G v = fun p => ENNReal.ofReal (g p + 2⁻¹ * |F.gD v p|) := by
      funext p
      have two : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos two_pos]; norm_num
      simp only [hG]
      rw [ENNReal.ofReal_add (g0 p) (mul_nonneg (by norm_num) (abs_nonneg _)), ENNReal.ofReal_mul (by norm_num),
        ← Real.enorm_eq_ofReal_abs, Real.enorm_of_nonneg (g0 p), two]
    have t : ∫⁻ p, G v p ∂box = ENNReal.ofReal (A v) := by
      rw [e]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_box _ c1) (Filter.Eventually.of_forall n1)]
      congr 1
      have c2 : Continuous fun p => (2⁻¹:ℝ) * |F.gD v p| := continuous_const.mul (F.gD_cont v).abs
      have j1 : Integrable g box := integrable_box _ gc
      have j2 : Integrable (fun p => (2⁻¹:ℝ) * |F.gD v p|) box := integrable_box _ c2
      rw [integral_add j1 j2, integral_const_mul]
    rw [t, ENNReal.ofReal_rpow_of_nonneg (A0 v) (by norm_num), ← Real.sqrt_eq_rpow]
  rw [lhs, rhs, rhs, rhs, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))] at gn

  set r : R3 → ℝ := fun p => F.n2 p * √(F.n2 p) with hr
  have rc : Continuous r := F.n2_cont.mul F.n2_cont.sqrt
  have r2 : (fun p => r p ^ 2) = fun p => F.n2 p ^ 3 := funext fun p => by
    simp only [hr]; rw [mul_pow, Real.sq_sqrt (F.n2_nn p)]; ring
  have ig : ∫ p, g p ∂box ≤ √F.E * √X := by
    have h := cs_box (fun p => √(F.n2 p)) r F.n2_cont.sqrt rc
    have e1 : (fun p => √(F.n2 p) * r p) = g := funext fun p => by
      simp only [hr, hg]
      have := Real.mul_self_sqrt (F.n2_nn p)
      calc √(F.n2 p) * (F.n2 p * √(F.n2 p)) = F.n2 p * (√(F.n2 p) * √(F.n2 p)) := by ring
        _ = F.n2 p ^ 2 := by rw [this]; ring
    have e2 : (fun p => √(F.n2 p) ^ 2) = F.n2 := funext fun p => Real.sq_sqrt (F.n2_nn p)
    rw [e1, e2, r2] at h
    rw [← Real.sqrt_mul F.E_nn]
    exact Real.le_sqrt_of_sq_le h
  have igD : ∀ v, ∫ p, |F.gD v p| ∂box ≤ 4 * (√X * √(F.M v)) := fun v => by
    have pt : ∀ p, |F.gD v p| ≤ 4 * (r p * √(F.mv v p)) := fun p => by
      have cs : |∑ i, ∑ j, F.S i j p * F.DS v i j p| ≤ √(F.n2 p) * √(F.mv v p) := by
        have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3 × Fin 3))
          (fun q => |F.S q.1 q.2 p|) (fun q => |F.DS v q.1 q.2 p|)
        simp only [sq_abs] at h
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
        refine le_trans ?_ h
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
      unfold gD
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (F.n2_nn p))]
      refine (mul_le_mul_of_nonneg_left cs (mul_nonneg (by norm_num) (F.n2_nn p))).trans (le_of_eq ?_)
      simp only [hr]; ring
    have sc : Continuous fun p => √(F.mv v p) := (F.mv_cont v).sqrt
    have h1 : ∫ p, |F.gD v p| ∂box ≤ ∫ p, 4 * (r p * √(F.mv v p)) ∂box :=
      integral_mono (integrable_box _ (F.gD_cont v).abs) (integrable_box _ (continuous_const.mul (rc.mul sc))) pt
    rw [integral_const_mul] at h1
    have h2 := cs_box r (fun p => √(F.mv v p)) rc sc
    have e3 : (fun p => √(F.mv v p) ^ 2) = F.mv v := funext fun p => Real.sq_sqrt (F.mv_nn v p)
    rw [e3, r2] at h2
    have h3 : ∫ p, r p * √(F.mv v p) ∂box ≤ √X * √(F.M v) := by
      rw [← Real.sqrt_mul X0]
      exact Real.le_sqrt_of_sq_le h2
    exact h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
  have Ab : ∀ v, A v ≤ √X * (√F.E + 2 * √(F.M v)) := fun v => by
    have h1 := igD v
    simp only [hA]
    have : √X * (√F.E + 2 * √(F.M v)) = √F.E * √X + 2⁻¹ * (4 * (√X * √(F.M v))) := by ring
    rw [this]
    exact add_le_add ig (mul_le_mul_of_nonneg_left h1 (by norm_num))
  set a := √F.E with hae
  set m1 := √(F.M 0) with hm1
  set m2 := √(F.M 1) with hm2
  set m3 := √(F.M 2) with hm3
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have n1 : 0 ≤ m1 := Real.sqrt_nonneg _
  have n2' : 0 ≤ m2 := Real.sqrt_nonneg _
  have n3 : 0 ≤ m3 := Real.sqrt_nonneg _
  set s := √X with hs
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have sX : s ^ 2 = X := Real.sq_sqrt X0
  have sq : X ^ 2 ≤ A 0 * A 1 * A 2 := by
    have := pow_le_pow_left₀ X0 gn 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (A0 _), Real.sq_sqrt (A0 _), Real.sq_sqrt (A0 _)] at this
  have prod : s ^ 4 ≤ s ^ 3 * ((a + 2 * m1) * (a + 2 * m2) * (a + 2 * m3)) := by
    have e : s ^ 4 = X ^ 2 := by rw [← sX]; ring
    rw [e]
    refine sq.trans ((mul_le_mul (mul_le_mul (Ab 0) (Ab 1) (A0 _) (by positivity)) (Ab 2) (A0 _)
      (by positivity)).trans (le_of_eq ?_))
    rw [← hm1, ← hm2, ← hm3]
    ring
  have sle : s ≤ (a + 2 * m1) * (a + 2 * m2) * (a + 2 * m3) := by
    rcases eq_or_lt_of_le s0 with hz | hp
    · rw [← hz]; positivity
    have : s ^ 3 * s ≤ s ^ 3 * ((a + 2 * m1) * (a + 2 * m2) * (a + 2 * m3)) := by
      calc s ^ 3 * s = s ^ 4 := by ring
        _ ≤ _ := prod
    exact le_of_mul_le_mul_left this (pow_pos hp 3)
  have amgm : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x * y * z ≤ ((x + y + z) / 3) ^ 3 := by
    intro x y z x0 y0 z0
    nlinarith [mul_nonneg x0 (sq_nonneg (y - z)), mul_nonneg y0 (sq_nonneg (x - z)),
      mul_nonneg z0 (sq_nonneg (x - y)), mul_nonneg (add_nonneg (add_nonneg x0 y0) z0)
        (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (x - z)))]
  have D0 : F.D = m1 ^ 2 + m2 ^ 2 + m3 ^ 2 := by
    rw [hm1, hm2, hm3, Real.sq_sqrt (F.M_nn _), Real.sq_sqrt (F.M_nn _), Real.sq_sqrt (F.M_nn _)]
    unfold D
    rw [Fin.sum_univ_three]
  have msum : (m1 + m2 + m3) / 3 ≤ √(F.D / 3) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [D0]
    nlinarith [sq_nonneg (m1 - m2), sq_nonneg (m2 - m3), sq_nonneg (m1 - m3)]
  have b1 : (a + 2 * m1) * (a + 2 * m2) * (a + 2 * m3) ≤ (a + 2 * √(F.D / 3)) ^ 3 := by
    refine (amgm _ _ _ (by positivity) (by positivity) (by positivity)).trans
      (pow_le_pow_left₀ (by positivity) ?_ 3)
    linarith
  have fin := pow_le_pow_left₀ s0 (sle.trans b1) 2
  rw [sX, ← pow_mul] at fin
  exact fin

theorem static {ν l : ℝ} (hν : 0 < ν) (l0 : 0 < l) (l1 : l < 1) :
    4 * |∫ p, F.det p ∂box| ≤ 2 * ν * F.D + 2 * F.E ^ 3 / (729 * l ^ 2 * ν ^ 3)
      + √(8 / 27) * √F.E ^ 3 / √(1 - l) := by
  have m0 : 0 < 1 - l := by linarith
  set r : R3 → ℝ := fun p => F.n2 p * √(F.n2 p) with hr
  have rc : Continuous r := F.n2_cont.mul F.n2_cont.sqrt
  set J := ∫ p, r p ∂box with hJ
  have J0 : 0 ≤ J := integral_nonneg fun p => mul_nonneg (F.n2_nn p) (Real.sqrt_nonneg _)
  set c : ℝ := 3 * √6 with hc
  have c0 : 0 < c := by positivity
  have pt : ∀ p, |F.det p| ≤ r p / c := by
    intro p
    have hH : (Matrix.of fun i j => F.S i j p).IsHermitian := by
      refine Matrix.IsHermitian.ext fun i j => ?_
      simpa using F.symm p i j
    have ht : (Matrix.of fun i j => F.S i j p).trace = 0 := by
      simpa [Matrix.trace] using F.trace p
    have h := det_bound _ hH ht
    have h' : 54 * F.det p ^ 2 ≤ F.n2 p ^ 3 := by simpa [det, n2] using h
    have e : (r p / c) ^ 2 = F.n2 p ^ 3 / 54 := by
      simp only [hr, hc]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (F.n2_nn p), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
      ring
    have h2 : |F.det p| ^ 2 ≤ (r p / c) ^ 2 := by
      rw [sq_abs, e]; linarith
    exact (sq_le_sq₀ (abs_nonneg _) (div_nonneg (mul_nonneg (F.n2_nn p) (Real.sqrt_nonneg _)) c0.le)).1 h2
  have dI : |∫ p, F.det p ∂box| ≤ J / c := by
    have h := norm_integral_le_of_norm_le (μ := box) (f := F.det) ((integrable_box r rc).div_const c)
      (Filter.Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using pt p)
    rwa [Real.norm_eq_abs, integral_div, ← hJ] at h
  set X : ℝ := ∫ p, F.n2 p ^ 3 ∂box with hX
  have r2 : (fun p => r p ^ 2) = fun p => F.n2 p ^ 3 := funext fun p => by
    simp only [hr]; rw [mul_pow, Real.sq_sqrt (F.n2_nn p)]; ring
  have e2 : (fun p => √(F.n2 p) ^ 2) = F.n2 := funext fun p => Real.sq_sqrt (F.n2_nn p)
  have h1 : J ^ 2 ≤ F.E * ∫ p, F.n2 p ^ 2 ∂box := by
    have h := cs_box (fun p => √(F.n2 p)) F.n2 F.n2_cont.sqrt F.n2_cont
    have e1 : (fun p => √(F.n2 p) * F.n2 p) = r := funext fun p => by simp only [hr]; ring
    rw [e1, e2] at h
    exact h
  have h2 : (∫ p, F.n2 p ^ 2 ∂box) ^ 2 ≤ F.E * X := by
    have h := cs_box (fun p => √(F.n2 p)) r F.n2_cont.sqrt rc
    have e1 : (fun p => √(F.n2 p) * r p) = fun p => F.n2 p ^ 2 := funext fun p => by
      simp only [hr]
      have := Real.mul_self_sqrt (F.n2_nn p)
      calc √(F.n2 p) * (F.n2 p * √(F.n2 p)) = F.n2 p * (√(F.n2 p) * √(F.n2 p)) := by ring
        _ = F.n2 p ^ 2 := by rw [this]; ring
    rw [e1, e2, r2] at h
    exact h
  have E0 := F.E_nn
  have D0 := F.D_nn
  set u : ℝ := 2 * √(F.D / 3) with hu
  set v : ℝ := √F.E with hv
  have u0 : 0 ≤ u := by positivity
  have v0 : 0 ≤ v := Real.sqrt_nonneg _
  have v2 : v ^ 2 = F.E := Real.sq_sqrt E0
  have Xb : X ≤ (u + v) ^ 6 := by
    rw [add_comm]
    exact F.sobolev
  have J4 : J ^ 4 ≤ F.E ^ 3 * (u + v) ^ 6 := by
    calc J ^ 4 = (J ^ 2) ^ 2 := by ring
      _ ≤ (F.E * ∫ p, F.n2 p ^ 2 ∂box) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = F.E ^ 2 * (∫ p, F.n2 p ^ 2 ∂box) ^ 2 := by ring
      _ ≤ F.E ^ 2 * (F.E * X) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = F.E ^ 3 * X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left Xb (pow_nonneg E0 3)
  have c4 : c ^ 4 = 2916 := by
    have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    rw [hc, mul_pow, show √6 ^ 4 = (√6 ^ 2) ^ 2 by ring, h6]
    norm_num
  set y : ℝ := 4 * |∫ p, F.det p ∂box| with hy
  have y0 : 0 ≤ y := by positivity
  have y4 : y ^ 4 ≤ 64 / 729 * F.E ^ 3 * (u + v) ^ 6 := by
    calc y ^ 4 ≤ (4 * (J / c)) ^ 4 := pow_le_pow_left₀ y0 (mul_le_mul_of_nonneg_left dI (by norm_num)) 4
      _ = 256 * J ^ 4 / 2916 := by rw [mul_pow, div_pow, c4]; ring
      _ ≤ 256 * (F.E ^ 3 * (u + v) ^ 6) / 2916 := by gcongr
      _ = 64 / 729 * F.E ^ 3 * (u + v) ^ 6 := by ring
  set κ : ℝ := √(√(64 / 729 * F.E ^ 3)) with hκ
  have κ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have κ4 : κ ^ 4 = 64 / 729 * F.E ^ 3 := by
    have z : 0 ≤ 64 / 729 * F.E ^ 3 := mul_nonneg (by norm_num) (pow_nonneg E0 3)
    rw [hκ, show ∀ w : ℝ, √(√w) ^ 4 = (√(√w) ^ 2) ^ 2 from fun w => by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt z]
  have p6 : ∀ w : ℝ, 0 ≤ w → (w * √w) ^ 4 = w ^ 6 := fun w hw => by
    rw [mul_pow, show √w ^ 4 = (√w ^ 2) ^ 2 by ring, Real.sq_sqrt hw]; ring
  have ylin : y ≤ κ * ((u + v) * √(u + v)) := by
    have h' : y ^ 4 ≤ (κ * ((u + v) * √(u + v))) ^ 4 := by
      rw [mul_pow κ, κ4, p6 _ (add_nonneg u0 v0)]
      exact y4
    exact (pow_le_pow_iff_left₀ y0 (mul_nonneg κ0 (mul_nonneg (add_nonneg u0 v0) (Real.sqrt_nonneg _)))
      (by norm_num)).1 h'
  have split : y ≤ κ * (u * √u / √l) + κ * (v * √v / √(1 - l)) := by
    rw [← mul_add]
    exact ylin.trans (mul_le_mul_of_nonneg_left (three_halves u v l u0 v0 l0 l1) κ0)
  have l4 : √l ^ 4 = l ^ 2 := by
    rw [show √l ^ 4 = (√l ^ 2) ^ 2 by ring, Real.sq_sqrt l0.le]
  have m4 : √(1 - l) ^ 4 = (1 - l) ^ 2 := by
    rw [show √(1 - l) ^ 4 = (√(1 - l) ^ 2) ^ 2 by ring, Real.sq_sqrt m0.le]
  have u6 : u ^ 6 = 64 / 27 * F.D ^ 3 := by
    have h : √(F.D / 3) ^ 2 = F.D / 3 := Real.sq_sqrt (div_nonneg D0 (by norm_num))
    rw [hu, mul_pow, show √(F.D / 3) ^ 6 = (√(F.D / 3) ^ 2) ^ 3 by ring, h]
    ring
  have first : κ * (u * √u / √l) ≤ 2 * ν * F.D + 2 * (F.E ^ 3 / l ^ 2) / (729 * ν ^ 3) := by
    refine young4 hν (div_nonneg (pow_nonneg E0 3) (sq_nonneg _)) D0
      (mul_nonneg κ0 (div_nonneg (mul_nonneg u0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))) (le_of_eq ?_)
    rw [mul_pow, div_pow, κ4, p6 u u0, l4, u6]
    ring
  have second : κ * (v * √v / √(1 - l)) = √(8 / 27) * v ^ 3 / √(1 - l) := by
    have a0 : 0 ≤ κ * (v * √v / √(1 - l)) :=
      mul_nonneg κ0 (div_nonneg (mul_nonneg v0 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have b0 : 0 ≤ √(8 / 27) * v ^ 3 / √(1 - l) :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg v0 3)) (Real.sqrt_nonneg _)
    refine (pow_left_inj₀ a0 b0 (by norm_num : (4:ℕ) ≠ 0)).1 ?_
    have k4 : √(8 / 27 : ℝ) ^ 4 = (8 / 27) ^ 2 := by
      rw [show √(8 / 27 : ℝ) ^ 4 = (√(8 / 27 : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    rw [mul_pow, div_pow, κ4, p6 v v0, div_pow, mul_pow, k4, m4, ← v2]
    ring
  have e : 2 * (F.E ^ 3 / l ^ 2) / (729 * ν ^ 3) = 2 * F.E ^ 3 / (729 * l ^ 2 * ν ^ 3) := by
    have : l ≠ 0 := l0.ne'
    have : ν ≠ 0 := hν.ne'
    field_simp
  rw [e] at first
  rw [second] at split
  linarith

end Per3

end

end Jacobs.Geometry.Periodic

#print axioms Jacobs.Geometry.Periodic.lw
#print axioms Jacobs.Geometry.Periodic.Per3.sobolev
#print axioms Jacobs.Geometry.Periodic.Per3.static
