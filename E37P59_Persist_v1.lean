import E37P59_Slab_v1
import E37P58_Flow_v1

set_option linter.all false

open MeasureTheory Set Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon Jacobs.Geometry.Fluct Jacobs.Geometry.Periodic
open Jacobs.Geometry.Supply (good_along dE)
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Slab

variable {u₀ f : Field} {u : ℝ → Field} {Tstar : ENNReal} {T : ℝ}

lemma mild_before (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) {t : ℝ} (ht : 0 ≤ t)
    (htT : t < Tstar.toReal) : MildSolution 2 1 t u₀ u :=
  hmax.mild t ht ((ENNReal.ofReal_lt_iff_lt_toReal ht htop).2 htT)

lemma log_ftc (D : Data u₀) (h0 : 0 < total u₀) (hu : MildSolution 2 1 T u₀ u) (hT : 0 ≤ T) :
    ContinuousOn (fun s => (2 * stretching (u s) - 2 * lapSq (u s)) / gradSq (u s)) (Icc 0 T)
    ∧ ∫ s in (0:ℝ)..T, (2 * stretching (u s) - 2 * lapSq (u s)) / gradSq (u s)
        = Real.log (gradSq (u T)) - Real.log (gradSq u₀) := by
  have G0 : ∀ s ∈ Icc (0:ℝ) T, 0 < gradSq (u s) := fun s hs => grad_pos_along one_pos hu D h0 hs
  have cG := gradSq_cont hu
  have c : ContinuousOn (fun s => (2 * stretching (u s) - 2 * lapSq (u s)) / gradSq (u s)) (Icc 0 T) :=
    ((continuousOn_const.mul (stretching_continuous one_pos hu D hT)).sub
      (continuousOn_const.mul (lapSq_cont hu))).div cG fun s hs => (G0 s hs).ne'
  refine ⟨c, ?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun s => Real.log (gradSq (u s)))
    (f' := fun s => (2 * stretching (u s) - 2 * lapSq (u s)) / gradSq (u s)) hT
    (cG.log fun s hs => (G0 s hs).ne') (fun x hx => ?_) (c.intervalIntegrable_of_Icc hT)
  · rw [h, hu.initial]
  · have hx' : x ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self hx
    have d := (Jacobs.Geometry.Moments.balances one_pos hu D hx').2.1
    have dl := (d.log (G0 x hx').ne').hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    exact dl.congr_deriv (by ring)

lemma log_le (D : Data u₀) (h0 : 0 < total u₀) (hu : MildSolution 2 1 T u₀ u) (hT : 0 ≤ T)
    (g b : ℝ → ℝ) (ig : IntervalIntegrable g volume 0 T) (cb : ContinuousOn b (Icc 0 T))
    (le : ∀ s ∈ Icc (0:ℝ) T, (2 * stretching (u s) - 2 * lapSq (u s)) / gradSq (u s) ≤ g s + b s) :
    Real.log (gradSq (u T)) - Real.log (gradSq u₀) - ∫ s in (0:ℝ)..T, b s ≤ ∫ s in (0:ℝ)..T, g s := by
  obtain ⟨c, e⟩ := log_ftc D h0 hu hT
  have ib := cb.intervalIntegrable_of_Icc (μ := volume) hT
  have m := intervalIntegral.integral_mono_on hT (c.intervalIntegrable_of_Icc hT) (ig.add ib) le
  rw [e, intervalIntegral.integral_add ig ib] at m
  linarith

lemma zero_of_total {w : Field} (G : Good w) (z : total w = 0) : w = 0 := by
  have n0 : ∀ k, 0 ≤ modeE w k := fun k => Finset.sum_nonneg fun a _ => sq_nonneg _
  have s : Summable fun k => modeE w k := by
    refine Summable.of_nonneg_of_le n0 (fun k => ?_) (summable_grad (i2 G))
    by_cases h : k = 0
    · have : modeE w k = 0 := by rw [h]; simp [modeE, G.z]
      rw [this, mul_zero]
    · have w1 : 1 ≤ waveSq k := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 h
        have a : (1:ℝ) ≤ ((k i : ℤ) : ℝ) ^ 2 := by
          have : (1:ℤ) ≤ (k i) ^ 2 := by
            have := mul_self_pos.2 hi
            rw [sq]; omega
          exact_mod_cast this
        have b : (1:ℝ) ≤ modeSq k := a.trans (Finset.single_le_sum (f := fun j => ((k j : ℤ) : ℝ) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))
        have c : (1:ℝ) ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
        unfold waveSq
        nlinarith
      exact le_mul_of_one_le_left (n0 k) w1
  funext k a
  have hs : HasSum (fun k => modeE w k) 0 := by
    have := s.hasSum
    rwa [show (∑' k, modeE w k) = 0 from z] at this
  have all := (hasSum_zero_iff_of_nonneg n0).1 hs
  show w k a = 0
  have m : modeE w k = 0 := congrFun all k
  have one := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg ‖w k a‖)).1 m a (Finset.mem_univ a)
  exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 one)

theorem planes_fixed (D : Data u₀) (h0 : 0 < total u₀) (hu : MildSolution 2 1 T u₀ u) (hT : 0 ≤ T)
    (d : ℕ → Mode) (hd : ∀ m, d m ≠ 0) (K n : ℕ) (g : ℝ → ℝ) (ig : IntervalIntegrable g volume 0 T)
    (le : ∀ s ∈ Icc (0:ℝ) T, (2 * stretching (rest d K n (u s)) - lapSq (u s)) / gradSq (u s) ≤ g s) :
    Real.log (gradSq (u T)) - Real.log (gradSq u₀) - 5 * n * (2 * K + 1) / 2 * total u₀
      ≤ ∫ s in (0:ℝ)..T, g s := by
  have cG := gradSq_cont hu
  have L := log_le D h0 hu hT g (fun s => 5 * n * (2 * K + 1) * gradSq (u s)) ig
    (continuousOn_const.mul cG) (fun s hs => by
      have R := planes_log_rate (good_along D hu hs) (grad_pos_along one_pos hu D h0 hs) d hd K n
      refine R.trans (add_le_add (le s hs) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      have := gnn (rest d K n (u s)); linarith)
  have en := energy_along one_pos hu D (right_mem_Icc.2 hT)
  have t0 := total_nn (u T)
  have ib : ∫ s in (0:ℝ)..T, 5 * (n:ℝ) * (2 * K + 1) * gradSq (u s)
      ≤ 5 * n * (2 * K + 1) / 2 * total u₀ := by
    rw [intervalIntegral.integral_const_mul]
    have : ∫ s in (0:ℝ)..T, gradSq (u s) ≤ total u₀ / 2 := by linarith
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (le_of_eq (by ring))
  linarith

def ax (m : ℕ) : Mode := Pi.single (Fin.ofNat 3 m) 1

lemma ax_ne (m : ℕ) : ax m ≠ 0 := by
  unfold ax
  intro h
  have := congrFun h (Fin.ofNat 3 m)
  rw [Pi.single_eq_same] at this
  exact one_ne_zero this

lemma dot_single (i : Fin 3) (k : Mode) : dot (Pi.single i 1) k = k i := by
  unfold dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma rest_ax (f : Field) : rest ax 0 3 f = res (fun k => ∀ i, k i ≠ 0) f := by
  funext k a
  have e : surv ax 0 3 k ↔ ∀ i, k i ≠ 0 := by
    unfold surv
    constructor
    · intro H i hi
      have := H i.val i.isLt
      have ea : ax i.val = Pi.single i 1 := by
        unfold ax
        congr 1
        exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rw [ea, dot_single] at this
      exact this (by simp [hi])
    · intro H m hm h
      have ea : ax m = Pi.single (⟨m, hm⟩ : Fin 3) 1 := by
        unfold ax
        congr 1
        exact Fin.ext (Nat.mod_eq_of_lt hm)
      rw [ea, dot_single] at h
      exact H ⟨m, hm⟩ (abs_nonpos_iff.1 (by simpa using h))
  unfold rest res
  by_cases h : ∀ i, k i ≠ 0
  · rw [if_pos (e.2 h), if_pos h]
  · rw [if_neg (fun H => h (e.1 H)), if_neg h]

lemma removed_le (G : Good f) :
    gradSq f - gradSq (res (fun k => ∀ i, k i ≠ 0) f) ≤ ∑ i, gradSq (mn i f) := by
  have sym : ∀ k : Mode, (∀ i, (-k) i ≠ 0) ↔ ∀ i, k i ≠ 0 := fun k => by
    refine forall_congr' fun i => ?_
    simp
  have split := grad_res G (fun k => ∀ i, k i ≠ 0) sym
  have Gb := good_res G (fun k => ¬ ∀ i, k i ≠ 0) (fun k => not_congr (sym k))
  have le : gradSq (res (fun k => ¬ ∀ i, k i ≠ 0) f) ≤ ∑ i, gradSq (mn i f) := by
    unfold gradSq
    have s : ∀ i : Fin 3, Summable fun k => waveSq k * modeE (mn i f) k := fun i =>
      summable_grad (i2 (good_mn G i))
    rw [← Summable.tsum_finsetSum (fun i _ => s i)]
    refine Summable.tsum_le_tsum (fun k => ?_) (summable_grad (i2 Gb)) (summable_sum fun i _ => s i)
    have w0 : 0 ≤ waveSq k :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have n0 : ∀ g : Field, 0 ≤ modeE g k := fun g => Finset.sum_nonneg fun a _ => sq_nonneg _
    by_cases h : ∀ i, k i ≠ 0
    · have z : modeE (res (fun k => ¬ ∀ i, k i ≠ 0) f) k = 0 := by
        unfold modeE res; simp [h]
      rw [z, mul_zero]
      exact Finset.sum_nonneg fun i _ => mul_nonneg w0 (n0 _)
    · have h' := h
      push_neg at h'
      obtain ⟨i, hi⟩ := h'
      have e : modeE (res (fun k => ¬ ∀ i, k i ≠ 0) f) k = modeE (mn i f) k := by
        unfold modeE res mn; simp [h, hi]
      rw [e]
      exact Finset.single_le_sum (f := fun i => waveSq k * modeE (mn i f) k)
        (fun i _ => mul_nonneg w0 (n0 _)) (Finset.mem_univ i)
  linarith

theorem off_coordinate_planes_sq (G : Good f) :
    (stretching f - stretching (res (fun k => ∀ i, k i ≠ 0) f)) ^ 2
      ≤ 15 * (∑ i, gradSq (mn i f)) * gradSq f * lapSq f := by
  have P := planes_sq G ax ax_ne 0 3
  rw [rest_ax] at P
  refine P.trans ?_
  have r := removed_le G
  have e : (5:ℝ) * ((3:ℕ):ℝ) * (2 * ((0:ℕ):ℝ) + 1) = 15 := by norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left r (by norm_num)) (gnn f)) (lnn f)

theorem off_coordinate_planes_flow (D : Data u₀) (h0 : 0 < total u₀) (hu : MildSolution 2 1 T u₀ u)
    (hT : 0 ≤ T) (g : ℝ → ℝ) (ig : IntervalIntegrable g volume 0 T)
    (le : ∀ s ∈ Icc (0:ℝ) T,
      (2 * stretching (res (fun k => ∀ i, k i ≠ 0) (u s)) - lapSq (u s)) / gradSq (u s) ≤ g s) :
    Real.log (gradSq (u T)) - Real.log (gradSq u₀) - 15 / 2 * total u₀ ≤ ∫ s in (0:ℝ)..T, g s := by
  have P := planes_fixed D h0 hu hT ax ax_ne 0 3 g ig (fun s hs => by rw [rest_ax]; exact le s hs)
  have e : (5:ℝ) * ((3:ℕ):ℝ) * (2 * ((0:ℕ):ℝ) + 1) / 2 = 15 / 2 := by norm_num
  rwa [e] at P

lemma log_grad_top (D : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u)
    (htop : Tstar ≠ ⊤) (X : ℝ) :
    ∃ t ∈ Ico (0:ℝ) Tstar.toReal, X ≤ Real.log (gradSq (u t)) := by
  have Tm0 : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp X := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; exact Real.exp_pos _
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 64 * π ^ 2 / 3 / (2 * e ^ 2) := ⟨_, rfl⟩
  have c0 : (0:ℝ) < 64 * π ^ 2 / 3 := by positivity
  have δ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨t, ht⟩ : ∃ t, t = max 0 (Tstar.toReal - δ) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; exact le_max_left _ _
  have tT : t < Tstar.toReal := by rw [ht]; exact max_lt Tm0 (by linarith)
  refine ⟨t, ⟨t0, tT⟩, ?_⟩
  have rate := lifespan_rate D h0 hmax htop t0 tT
  have gap : Tstar.toReal - t ≤ δ := by
    have : Tstar.toReal - δ ≤ t := by rw [ht]; exact le_max_right _ _
    linarith
  have G0 : 0 < gradSq (u t) :=
    grad_pos_along one_pos (mild_before hmax htop t0 tT) D h0 ⟨t0, le_rfl⟩
  have big : e < gradSq (u t) := by
    by_contra bad
    have bad' := not_lt.1 bad
    have s : gradSq (u t) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ G0.le bad' 2
    have m : gradSq (u t) ^ 2 * (Tstar.toReal - t) ≤ e ^ 2 * δ :=
      mul_le_mul s gap (by linarith) (sq_nonneg _)
    have v : e ^ 2 * δ = 64 * π ^ 2 / 3 / 2 := by
      rw [hδ]; field_simp
    linarith
  rw [he] at big
  have := Real.log_lt_log (Real.exp_pos X) big
  rw [Real.log_exp] at this
  exact this.le

theorem generic_excess (D : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u)
    (htop : Tstar ≠ ⊤) (d : ℕ → Mode) (hd : ∀ m, d m ≠ 0) :
    ∃ N : ℝ → ℕ, MonotoneOn N (Ico 0 Tstar.toReal)
      ∧ (∀ M : ℕ, ∃ t₁ ∈ Ico (0:ℝ) Tstar.toReal, ∀ t ∈ Ico t₁ Tstar.toReal, M ≤ N t)
      ∧ ∀ t ∈ Ico (0:ℝ) Tstar.toReal, ∀ g : ℝ → ℝ, IntervalIntegrable g volume 0 t →
          (∀ s ∈ Icc (0:ℝ) t,
            (2 * stretching (rest d (N s) (N s) (u s)) - lapSq (u s)) / gradSq (u s) ≤ g s) →
          Real.log (gradSq (u t)) - Real.log (gradSq u₀) - 15 * total u₀ ≤ ∫ s in (0:ℝ)..t, g s := by
  have Tm0 : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun s => total (u s) := ⟨_, rfl⟩
  have zT : (0:ℝ) ∈ Ico (0:ℝ) Tstar.toReal := ⟨le_rfl, Tm0⟩
  have E0 : E 0 = total u₀ := by
    rw [hE]; show total (u 0) = _
    rw [(mild_before hmax htop le_rfl Tm0).initial]
  have dEat : ∀ b, 0 ≤ b → b < Tstar.toReal → ∀ x ∈ Ioo (0:ℝ) b,
      HasDerivAt E (-(2 * gradSq (u x))) x := by
    intro b b0 bT x hx
    have hu := mild_before hmax htop b0 bT
    rw [hE]
    exact (dE D hu (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have cE : ∀ b, 0 ≤ b → b < Tstar.toReal → ContinuousOn E (Icc 0 b) := by
    intro b b0 bT x hx
    have hu := mild_before hmax htop b0 bT
    rw [hE]
    exact (dE D hu hx).continuousWithinAt
  have anti : StrictAntiOn E (Ico 0 Tstar.toReal) := by
    intro a ha b hb ab
    have hu := mild_before hmax htop hb.1 hb.2
    have s : StrictAntiOn E (Icc 0 b) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 b) (cE b hb.1 hb.2) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(dEat b hb.1 hb.2 x hx).deriv]
      have G0 := grad_pos_along one_pos hu D h0 (Ioo_subset_Icc_self hx)
      linarith
    exact s ⟨ha.1, ab.le⟩ ⟨hb.1, le_rfl⟩ ab
  obtain ⟨m, hm⟩ : ∃ m, m = sInf (E '' Ico (0:ℝ) Tstar.toReal) := ⟨_, rfl⟩
  have ne : (E '' Ico (0:ℝ) Tstar.toReal).Nonempty := ⟨E 0, 0, zT, rfl⟩
  have En : ∀ s, 0 ≤ E s := fun s => by rw [hE]; exact total_nn _
  have bdd : BddBelow (E '' Ico (0:ℝ) Tstar.toReal) := ⟨0, by
    rintro y ⟨s, _, rfl⟩; exact En s⟩
  have m0 : 0 ≤ m := by
    rw [hm]; exact le_csInf ne (by rintro y ⟨s, _, rfl⟩; exact En s)
  have mle : ∀ s ∈ Ico (0:ℝ) Tstar.toReal, m ≤ E s := fun s hs => by
    rw [hm]; exact csInf_le bdd ⟨s, hs, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun s => (E s - m) / 2 := ⟨_, rfl⟩
  have Rpos : ∀ s ∈ Ico (0:ℝ) Tstar.toReal, 0 < R s := by
    intro s hs
    have s' : (s + Tstar.toReal) / 2 ∈ Ico (0:ℝ) Tstar.toReal :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have lt := anti hs s' (by linarith [hs.2])
    have := mle _ s'
    rw [hR]; show 0 < (E s - m) / 2
    linarith
  have Ranti : ∀ a ∈ Ico (0:ℝ) Tstar.toReal, ∀ b ∈ Ico (0:ℝ) Tstar.toReal, a ≤ b → R b ≤ R a := by
    intro a ha b hb ab
    have := anti.antitoneOn ha hb ab
    rw [hR]; show (E b - m) / 2 ≤ (E a - m) / 2
    linarith
  have R00 := Rpos 0 zT
  have R0le : R 0 ≤ total u₀ / 2 := by
    rw [hR]; show (E 0 - m) / 2 ≤ total u₀ / 2
    rw [E0]; linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℕ, N = fun s => ⌊Real.sqrt (Real.sqrt (R 0 / R s))⌋₊ := ⟨_, rfl⟩
  refine ⟨N, ?_, ?_, ?_⟩
  · intro a ha b hb ab
    rw [hN]
    refine Nat.floor_mono (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_))
    exact div_le_div_of_nonneg_left R00.le (Rpos b hb) (Ranti a ha b hb ab)
  · intro M
    obtain ⟨ε, hε⟩ : ∃ ε, ε = R 0 / ((M:ℝ) ^ 4 + 1) := ⟨_, rfl⟩
    have M1 : (0:ℝ) < (M:ℝ) ^ 4 + 1 := by positivity
    have ε0 : 0 < ε := by rw [hε]; exact div_pos R00 M1
    have lt : sInf (E '' Ico (0:ℝ) Tstar.toReal) < m + 2 * ε := by rw [← hm]; linarith
    obtain ⟨y, ⟨t₁, ht₁, rfl⟩, hy⟩ := exists_lt_of_csInf_lt ne lt
    refine ⟨t₁, ht₁, fun t ht => ?_⟩
    have tI : t ∈ Ico (0:ℝ) Tstar.toReal := ⟨ht₁.1.trans ht.1, ht.2⟩
    have Rt := Rpos t tI
    have small : R t < ε := by
      have a := Ranti t₁ ht₁ t tI ht.1
      have b : R t₁ < ε := by
        rw [hR]; show (E t₁ - m) / 2 < ε
        linarith
      linarith
    have big : (M:ℝ) ^ 4 ≤ R 0 / R t := by
      rw [le_div_iff₀ Rt]
      have a : (M:ℝ) ^ 4 * R t ≤ ((M:ℝ) ^ 4 + 1) * ε :=
        mul_le_mul (by linarith) small.le Rt.le M1.le
      have b : ((M:ℝ) ^ 4 + 1) * ε = R 0 := by rw [hε]; field_simp
      linarith
    rw [hN]
    refine Nat.le_floor (Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_))
    calc ((M:ℝ) ^ 2) ^ 2 = (M:ℝ) ^ 4 := by ring
      _ ≤ R 0 / R t := big
  · intro t ht g ig le
    have hu := mild_before hmax htop ht.1 ht.2
    have sub : ∀ s ∈ Icc (0:ℝ) t, s ∈ Ico (0:ℝ) Tstar.toReal := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
    have cG := gradSq_cont hu
    have cR : ContinuousOn R (Icc 0 t) := by
      rw [hR]; exact ((cE t ht.1 ht.2).sub continuousOn_const).div_const 2
    have cq : ContinuousOn (fun s => Real.sqrt (R 0 / R s)) (Icc 0 t) :=
      (continuousOn_const.div cR fun s hs => (Rpos s (sub s hs)).ne').sqrt
    have cb : ContinuousOn (fun s => 15 * Real.sqrt (R 0 / R s) * gradSq (u s)) (Icc 0 t) :=
      (continuousOn_const.mul cq).mul cG
    have L := log_le D h0 hu ht.1 g _ ig cb (fun s hs => by
      have Gs := good_along D hu hs
      have G0 := grad_pos_along one_pos hu D h0 hs
      have rate := planes_log_rate Gs G0 d hd (N s) (N s)
      refine rate.trans (add_le_add (le s hs) ?_)
      have sI := sub s hs
      have Rs := Rpos s sI
      have one : 1 ≤ R 0 / R s := (one_le_div Rs).2 (Ranti 0 zT s sI hs.1)
      have s1 : 1 ≤ Real.sqrt (Real.sqrt (R 0 / R s)) :=
        Real.le_sqrt_of_sq_le (by rw [one_pow]; exact Real.le_sqrt_of_sq_le (by rw [one_pow]; exact one))
      have N1 : 1 ≤ N s := by rw [hN]; exact Nat.le_floor (by simpa using s1)
      have Nle : (N s : ℝ) ≤ Real.sqrt (Real.sqrt (R 0 / R s)) := by
        rw [hN]; exact Nat.floor_le (Real.sqrt_nonneg _)
      have N2 : (N s : ℝ) ^ 2 ≤ Real.sqrt (R 0 / R s) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg (N s)) Nle 2
        rwa [Real.sq_sqrt (Real.sqrt_nonneg _)] at this
      have N1r : (1:ℝ) ≤ (N s : ℝ) := by exact_mod_cast N1
      have coef : 5 * (N s : ℝ) * (2 * (N s : ℝ) + 1) ≤ 15 * Real.sqrt (R 0 / R s) := by
        nlinarith
      have diff : gradSq (u s) - gradSq (rest d (N s) (N s) (u s)) ≤ gradSq (u s) := by
        have := gnn (rest d (N s) (N s) (u s)); linarith
      have diff0 : 0 ≤ gradSq (u s) - gradSq (rest d (N s) (N s) (u s)) :=
        sub_nonneg.2 (grad_rest_le Gs d _ _)
      exact mul_le_mul coef diff diff0 (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
    have ib : ∫ s in (0:ℝ)..t, 15 * Real.sqrt (R 0 / R s) * gradSq (u s) ≤ 15 * total u₀ := by
      have e : (fun s => 15 * Real.sqrt (R 0 / R s) * gradSq (u s))
          =ᵐ[volume.restrict (uIoc 0 t)] fun s => 15 * Real.sqrt (R 0) * (gradSq (u s) / Real.sqrt (R s)) := by
        refine Eventually.of_forall fun s => ?_
        show 15 * Real.sqrt (R 0 / R s) * gradSq (u s) = 15 * Real.sqrt (R 0) * (gradSq (u s) / Real.sqrt (R s))
        rw [Real.sqrt_div R00.le]; ring
      rw [intervalIntegral.integral_congr_ae_restrict e, intervalIntegral.integral_const_mul]
      have ci : ContinuousOn (fun s => gradSq (u s) / Real.sqrt (R s)) (Icc 0 t) :=
        cG.div cR.sqrt fun s hs => (Real.sqrt_pos.2 (Rpos s (sub s hs))).ne'
      have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun s => -2 * Real.sqrt (R s)) (f' := fun s => gradSq (u s) / Real.sqrt (R s)) ht.1
        (continuousOn_const.mul cR.sqrt) (fun x hx => by
          have xI := sub x (Ioo_subset_Icc_self hx)
          have Rx := Rpos x xI
          have dR : HasDerivAt R (-(gradSq (u x))) x := by
            rw [hR]
            exact (((dEat t ht.1 ht.2 x hx).sub_const m).div_const 2).congr_deriv (by ring)
          have s0 : Real.sqrt (R x) ≠ 0 := (Real.sqrt_pos.2 Rx).ne'
          refine ((dR.sqrt Rx.ne').const_mul (-2)).congr_deriv ?_
          field_simp) (ci.intervalIntegrable_of_Icc ht.1)
      rw [ftc]
      have a := Real.sqrt_nonneg (R 0)
      have b := Real.sqrt_nonneg (R t)
      have sq := Real.sq_sqrt R00.le
      have c : Real.sqrt (R 0) * (-2 * Real.sqrt (R t) - -2 * Real.sqrt (R 0)) ≤ 2 * R 0 := by
        nlinarith [mul_nonneg a b]
      nlinarith
    linarith

theorem generic_modes (D : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u)
    (htop : Tstar ≠ ⊤) (d : ℕ → Mode) (hd : ∀ m, d m ≠ 0) :
    ∃ N : ℝ → ℕ, MonotoneOn N (Ico 0 Tstar.toReal)
      ∧ (∀ M : ℕ, ∃ t₁ ∈ Ico (0:ℝ) Tstar.toReal, ∀ t ∈ Ico t₁ Tstar.toReal, M ≤ N t)
      ∧ (∀ M : ℝ, ∃ t ∈ Ico (0:ℝ) Tstar.toReal, ∀ g : ℝ → ℝ, IntervalIntegrable g volume 0 t →
          (∀ s ∈ Icc (0:ℝ) t,
            (2 * stretching (rest d (N s) (N s) (u s)) - lapSq (u s)) / gradSq (u s) ≤ g s) →
          M ≤ ∫ s in (0:ℝ)..t, g s)
      ∧ (∀ M : ℝ, ∃ t ∈ Ico (0:ℝ) Tstar.toReal, ∀ g : ℝ → ℝ, IntervalIntegrable g volume 0 t →
          (∀ s ∈ Icc (0:ℝ) t, gradSq (rest d (N s) (N s) (u s)) ^ 2 ≤ g s) →
          M ≤ ∫ s in (0:ℝ)..t, g s)
      ∧ (∀ M : ℝ, ∃ t ∈ Ico (0:ℝ) Tstar.toReal, M < gradSq (rest d (N t) (N t) (u t))) := by
  obtain ⟨N, mono, top, main⟩ := generic_excess D h0 hmax htop d hd
  have excess : ∀ M : ℝ, ∃ t ∈ Ico (0:ℝ) Tstar.toReal, ∀ g : ℝ → ℝ, IntervalIntegrable g volume 0 t →
      (∀ s ∈ Icc (0:ℝ) t,
        (2 * stretching (rest d (N s) (N s) (u s)) - lapSq (u s)) / gradSq (u s) ≤ g s) →
      M ≤ ∫ s in (0:ℝ)..t, g s := by
    intro M
    obtain ⟨t, ht, big⟩ := log_grad_top D h0 hmax htop (M + Real.log (gradSq u₀) + 15 * total u₀)
    refine ⟨t, ht, fun g ig le => ?_⟩
    have := main t ht g ig le
    linarith
  have square : ∀ M : ℝ, ∃ t ∈ Ico (0:ℝ) Tstar.toReal, ∀ g : ℝ → ℝ, IntervalIntegrable g volume 0 t →
      (∀ s ∈ Icc (0:ℝ) t, gradSq (rest d (N s) (N s) (u s)) ^ 2 ≤ g s) →
      M ≤ ∫ s in (0:ℝ)..t, g s := by
    intro M
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 3 / (16 * π ^ 2) := ⟨_, rfl⟩
    have c0 : 0 < c := by rw [hc]; positivity
    obtain ⟨t, ht, ex⟩ := excess (c * M)
    refine ⟨t, ht, fun g ig le => ?_⟩
    have hu := mild_before hmax htop ht.1 ht.2
    have := ex (fun s => c * g s) (ig.const_mul c) (fun s hs => by
      have Gs := good_along D hu hs
      have G0 := grad_pos_along one_pos hu D h0 hs
      obtain ⟨w, hw⟩ : ∃ w, w = rest d (N s) (N s) (u s) := ⟨_, rfl⟩
      have Gw : Good w := by rw [hw]; exact good_rest Gs d _ _
      have gw : gradSq w ≤ gradSq (u s) := by rw [hw]; exact grad_rest_le Gs d _ _
      have lw : lapSq w ≤ lapSq (u s) := by rw [hw]; exact lap_rest_le Gs d _ _
      have le' := le s hs
      rw [← hw] at le' ⊢
      refine le_trans ?_ (mul_le_mul_of_nonneg_left le' c0.le)
      have w0 := gnn w
      have main' : 2 * stretching w - lapSq w ≤ c * gradSq w ^ 3 := by
        by_cases z : total w = 0
        · have zero : w = 0 := by
            exact zero_of_total Gw z
          have S0 : stretching w = 0 := by
            rw [stretch_det Gw]
            have m : ∀ p, mat w p = 0 := by
              intro p
              ext i l
              show Sm w i l p = 0
              simp [zero, Sm, U, ser, dF]
            simp [m]
          rw [S0]
          have := lnn w
          have : 0 ≤ c * gradSq w ^ 3 := mul_nonneg c0.le (pow_nonneg w0 3)
          linarith
        · have tpos : 0 < total w := lt_of_le_of_ne (total_nn _) (Ne.symm z)
          have E := excess_sharp (f := w) ⟨i3 Gw, Gw.d, Gw.r, Gw.z⟩ tpos (ν := 1/2) (by norm_num)
          have v : 3 * gradSq w ^ 3 / (256 * π ^ 2 * (1/2) ^ 3) = c * gradSq w ^ 3 / 2 := by
            rw [hc]; field_simp; ring
          rw [v] at E
          linarith
      have num : 2 * stretching w - lapSq (u s) ≤ c * gradSq w ^ 2 * gradSq (u s) := by
        have a : c * gradSq w ^ 3 = c * gradSq w ^ 2 * gradSq w := by ring
        have b : c * gradSq w ^ 2 * gradSq w ≤ c * gradSq w ^ 2 * gradSq (u s) :=
          mul_le_mul_of_nonneg_left gw (mul_nonneg c0.le (sq_nonneg _))
        linarith
      rw [div_le_iff₀ G0]
      exact num)
    rw [intervalIntegral.integral_const_mul] at this
    exact le_of_mul_le_mul_left this c0
  refine ⟨N, mono, top, excess, square, fun M => ?_⟩
  by_contra bad
  push_neg at bad
  have Tm0 : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  obtain ⟨t, ht, sq⟩ := square (M ^ 2 * Tstar.toReal + 1)
  have hu := mild_before hmax htop ht.1 ht.2
  have le : ∀ s ∈ Icc (0:ℝ) t, gradSq (rest d (N s) (N s) (u s)) ^ 2 ≤ M ^ 2 := by
    intro s hs
    have sI : s ∈ Ico (0:ℝ) Tstar.toReal := ⟨hs.1, hs.2.trans_lt ht.2⟩
    exact pow_le_pow_left₀ (gnn _) (bad s sI) 2
  have := sq (fun _ => M ^ 2) intervalIntegrable_const le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
  have : t * M ^ 2 ≤ Tstar.toReal * M ^ 2 := mul_le_mul_of_nonneg_right ht.2.le (sq_nonneg _)
  nlinarith

theorem leaves_every_plane (D : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u)
    (htop : Tstar ≠ ⊤) :
    ∃ (d : ℕ → Mode) (N : ℝ → ℕ), (∀ m, d m ≠ 0)
      ∧ (∀ e : Mode, e ≠ 0 → ∀ M : ℕ, ∃ t₁ ∈ Ico (0:ℝ) Tstar.toReal, ∀ t ∈ Ico t₁ Tstar.toReal,
          ∀ k : Mode, surv d (N t) (N t) k → (M:ℤ) < |dot e k|)
      ∧ (∀ M : ℝ, ∃ t ∈ Ico (0:ℝ) Tstar.toReal, M < gradSq (rest d (N t) (N t) (u t)))
      ∧ (∀ M : ℝ, ∃ t ∈ Ico (0:ℝ) Tstar.toReal, ∀ g : ℝ → ℝ, IntervalIntegrable g volume 0 t →
          (∀ s ∈ Icc (0:ℝ) t, gradSq (rest d (N s) (N s) (u s)) ^ 2 ≤ g s) →
          M ≤ ∫ s in (0:ℝ)..t, g s) := by
  have ne : Nonempty {k : Mode // k ≠ 0} := ⟨⟨ax 0, ax_ne 0⟩⟩
  obtain ⟨en, sur⟩ := exists_surjective_nat {k : Mode // k ≠ 0}
  obtain ⟨d, hd⟩ : ∃ d : ℕ → Mode, d = fun n => (en n).1 := ⟨_, rfl⟩
  have d0 : ∀ m, d m ≠ 0 := fun m => by rw [hd]; exact (en m).2
  obtain ⟨N, _, top, _, square, unb⟩ := generic_modes D h0 hmax htop d d0
  refine ⟨d, N, d0, fun e he M => ?_, unb, square⟩
  obtain ⟨n, hn⟩ := sur ⟨e, he⟩
  have dn : d n = e := by rw [hd]; show (en n).1 = e; rw [hn]
  obtain ⟨t₁, ht₁, big⟩ := top (max (n + 1) M)
  refine ⟨t₁, ht₁, fun t ht k sk => ?_⟩
  have b := big t ht
  have nlt : n < N t := by
    have := le_max_left (n+1) M
    omega
  have Mle : M ≤ N t := le_trans (le_max_right _ _) b
  have s := sk n nlt
  rw [dn] at s
  have : (M:ℤ) ≤ (N t : ℤ) := by exact_mod_cast Mle
  omega

end Jacobs.Geometry.Slab
