import E37P26_Rate_v3
import E37P32_Rate_v1

set_option autoImplicit false
set_option linter.all false

open MeasureTheory Set Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation
open Jacobs.Geometry.Agmon
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Price

def win (ν : ℝ) (u : ℝ → Field) (t T : ℝ) : Set ℝ :=
  {s | s ∈ Icc t T ∧ ν * lapSq (u s) < stretching (u s)}

variable {ν T : ℝ} {u₀ : Field} {u : ℝ → Field}

lemma win_measurable (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀)
    {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) : MeasurableSet (win ν u t T) := by
  have hT : 0 ≤ T := t0.trans tT
  have sub : Icc t T ⊆ Icc (0:ℝ) T := Icc_subset_Icc t0 le_rfl
  have c : ContinuousOn (fun s => stretching (u s) - ν * lapSq (u s)) (Icc t T) :=
    ((Jacobs.Geometry.Discrim.stretching_cont hν hu hD hT).mono sub).sub
      (continuousOn_const.mul ((OpenObligations.Torus.Energy.lapSq_cont hu).mono sub))
  have g : Continuous (IccExtend tT ((Icc t T).restrict (fun s => stretching (u s) - ν * lapSq (u s)))) :=
    c.restrict.Icc_extend'
  have e : win ν u t T = Icc t T ∩
      (IccExtend tT ((Icc t T).restrict (fun s => stretching (u s) - ν * lapSq (u s)))) ⁻¹' Ioi 0 := by
    ext s
    constructor
    · rintro ⟨hs, w⟩
      refine ⟨hs, ?_⟩
      rw [mem_preimage, IccExtend_of_mem tT _ hs]
      exact mem_Ioi.2 (sub_pos.2 w)
    · rintro ⟨hs, w⟩
      refine ⟨hs, ?_⟩
      have w' : 0 < IccExtend tT ((Icc t T).restrict (fun s => stretching (u s) - ν * lapSq (u s))) s := w
      rw [IccExtend_of_mem tT _ hs] at w'
      exact sub_pos.1 w'
  rw [e]
  exact measurableSet_Icc.inter (g.measurable measurableSet_Ioi)

lemma rise_le {a c : ℝ} (hac : a ≤ c) {W : Set ℝ} (hW : MeasurableSet W) (hWs : W ⊆ Icc a c)
    {g g' b : ℝ → ℝ} (gc : ContinuousOn g (Icc a c)) (bc : ContinuousOn b (Icc a c))
    (d : ∀ x ∈ Ioo a c, HasDerivAt g (g' x) x) (le : ∀ x ∈ Ioo a c, g' x ≤ W.indicator b x) :
    g c - g a ≤ ∫ x in W, b x := by
  have φi : IntegrableOn (W.indicator b) (Icc a c) := (bc.integrableOn_Icc).indicator hW
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hac gc
    (fun x hx => (d x hx).hasDerivWithinAt) φi le
  rw [intervalIntegral.integral_of_le hac, ← integral_Icc_eq_integral_Ioc, setIntegral_indicator hW,
    Set.inter_eq_self_of_subset_right hWs] at h
  exact h

lemma local_facts (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    {t x : ℝ} (t0 : 0 ≤ t) (hx : x ∈ Ioo t T) :
    0 < gradSq (u x)
      ∧ HasDerivAt (fun s => gradSq (u s)) (2 * stretching (u x) - 2 * ν * lapSq (u x)) x
      ∧ (x ∈ win ν u t T → 2 * stretching (u x) - 2 * ν * lapSq (u x)
            ≤ 3 * gradSq (u x) ^ 3 / (128 * π ^ 2 * ν ^ 3))
      ∧ (x ∉ win ν u t T → 2 * stretching (u x) - 2 * ν * lapSq (u x) ≤ 0) := by
  have xo : x ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt t0 hx.1, hx.2⟩
  have xc : x ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self xo
  refine ⟨grad_pos_along hν hu hD h0 xc, gradSq_deriv hν hu hD xo, fun _ => ?_, fun w => ?_⟩
  · have ex := excess_sharp (cls_along hν hu hD xc) (energy_never_vanishes hν hu hD h0 x xc) hν
    have e : 3 * gradSq (u x) ^ 3 / (128 * π ^ 2 * ν ^ 3)
        = 2 * (3 * gradSq (u x) ^ 3 / (256 * π ^ 2 * ν ^ 3)) := by ring
    rw [e]; linarith
  · have : ¬ ν * lapSq (u x) < stretching (u x) := fun c => w ⟨Ioo_subset_Icc_self hx, c⟩
    have := not_lt.1 this
    nlinarith

theorem time_price (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    (gradSq (u t) ^ 2)⁻¹ - (gradSq (u T) ^ 2)⁻¹ ≤ 3 / (64 * π ^ 2 * ν ^ 3) * volume.real (win ν u t T) := by
  have sub : Icc t T ⊆ Icc (0:ℝ) T := Icc_subset_Icc t0 le_rfl
  have pos : ∀ r ∈ Icc t T, 0 < gradSq (u r) := fun r hr => grad_pos_along hν hu hD h0 (sub hr)
  have W := win_measurable hν hu hD t0 tT
  have r := rise_le tT W (fun s hs => hs.1)
    (g := fun s => -((gradSq (u s) ^ 2)⁻¹)) (b := fun _ => 3 / (64 * π ^ 2 * ν ^ 3))
    (g' := fun x => 2 * (2 * stretching (u x) - 2 * ν * lapSq (u x)) / gradSq (u x) ^ 3)
    ((((gradSq_cont hu).mono sub).pow 2).inv₀ (fun s hs => (pow_pos (pos s hs) 2).ne')).neg continuousOn_const
    (fun x hx => by
      obtain ⟨G0, d, -, -⟩ := local_facts hν hu hD h0 t0 hx
      refine (((d.pow 2).inv (pow_pos G0 2).ne').neg).congr_deriv ?_
      have a := G0.ne'
      simp only [Nat.cast_ofNat, Pi.pow_apply]
      field_simp
      ring)
    (fun x hx => by
      obtain ⟨G0, -, up, down⟩ := local_facts hν hu hD h0 t0 hx
      have G3 : 0 < gradSq (u x) ^ 3 := pow_pos G0 3
      by_cases w : x ∈ win ν u t T
      · rw [indicator_of_mem w, div_le_iff₀ G3]
        have e : 3 / (64 * π ^ 2 * ν ^ 3) * gradSq (u x) ^ 3
            = 2 * (3 * gradSq (u x) ^ 3 / (128 * π ^ 2 * ν ^ 3)) := by ring
        rw [e]; linarith [up w]
      · rw [indicator_of_notMem w]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [down w]) G3.le)
  rw [setIntegral_const, smul_eq_mul, mul_comm] at r
  linarith

theorem energy_price (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    (gradSq (u t))⁻¹ - (gradSq (u T))⁻¹ ≤ 3 / (128 * π ^ 2 * ν ^ 3) * ∫ s in win ν u t T, gradSq (u s) := by
  have sub : Icc t T ⊆ Icc (0:ℝ) T := Icc_subset_Icc t0 le_rfl
  have pos : ∀ r ∈ Icc t T, 0 < gradSq (u r) := fun r hr => grad_pos_along hν hu hD h0 (sub hr)
  have W := win_measurable hν hu hD t0 tT
  have r := rise_le tT W (fun s hs => hs.1)
    (g := fun s => -((gradSq (u s))⁻¹)) (b := fun s => 3 / (128 * π ^ 2 * ν ^ 3) * gradSq (u s))
    (g' := fun x => (2 * stretching (u x) - 2 * ν * lapSq (u x)) / gradSq (u x) ^ 2)
    (((gradSq_cont hu).mono sub).inv₀ (fun s hs => (pos s hs).ne')).neg
    (continuousOn_const.mul ((gradSq_cont hu).mono sub))
    (fun x hx => by
      obtain ⟨G0, d, -, -⟩ := local_facts hν hu hD h0 t0 hx
      refine ((d.inv G0.ne').neg).congr_deriv ?_
      ring)
    (fun x hx => by
      obtain ⟨G0, -, up, down⟩ := local_facts hν hu hD h0 t0 hx
      have G2 : 0 < gradSq (u x) ^ 2 := pow_pos G0 2
      by_cases w : x ∈ win ν u t T
      · rw [indicator_of_mem w, div_le_iff₀ G2]
        have e : 3 / (128 * π ^ 2 * ν ^ 3) * gradSq (u x) * gradSq (u x) ^ 2
            = 3 * gradSq (u x) ^ 3 / (128 * π ^ 2 * ν ^ 3) := by ring
        rw [e]; exact up w
      · rw [indicator_of_notMem w]
        exact div_nonpos_of_nonpos_of_nonneg (down w) G2.le)
  rw [integral_const_mul] at r
  linarith

theorem log_price (hν : 0 < ν) (hu : MildSolution 2 ν T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀)
    {t : ℝ} (t0 : 0 ≤ t) (tT : t ≤ T) :
    Real.log (gradSq (u T)) - Real.log (gradSq (u t))
      ≤ 3 / (128 * π ^ 2 * ν ^ 3) * ∫ s in win ν u t T, gradSq (u s) ^ 2 := by
  have sub : Icc t T ⊆ Icc (0:ℝ) T := Icc_subset_Icc t0 le_rfl
  have pos : ∀ r ∈ Icc t T, 0 < gradSq (u r) := fun r hr => grad_pos_along hν hu hD h0 (sub hr)
  have W := win_measurable hν hu hD t0 tT
  have r := rise_le tT W (fun s hs => hs.1)
    (g := fun s => Real.log (gradSq (u s))) (b := fun s => 3 / (128 * π ^ 2 * ν ^ 3) * gradSq (u s) ^ 2)
    (g' := fun x => (2 * stretching (u x) - 2 * ν * lapSq (u x)) / gradSq (u x))
    (((gradSq_cont hu).mono sub).log (fun s hs => (pos s hs).ne'))
    (continuousOn_const.mul (((gradSq_cont hu).mono sub).pow 2))
    (fun x hx => by
      obtain ⟨G0, d, -, -⟩ := local_facts hν hu hD h0 t0 hx
      exact d.log G0.ne')
    (fun x hx => by
      obtain ⟨G0, -, up, down⟩ := local_facts hν hu hD h0 t0 hx
      by_cases w : x ∈ win ν u t T
      · rw [indicator_of_mem w, div_le_iff₀ G0]
        have e : 3 / (128 * π ^ 2 * ν ^ 3) * gradSq (u x) ^ 2 * gradSq (u x)
            = 3 * gradSq (u x) ^ 3 / (128 * π ^ 2 * ν ^ 3) := by ring
        rw [e]; exact up w
      · rw [indicator_of_notMem w]
        exact div_nonpos_of_nonpos_of_nonneg (down w) G0.le)
  rw [integral_const_mul] at r
  exact r

variable {Tstar : ENNReal}

def winLife (u : ℝ → Field) (t τ : ℝ) : Set ℝ :=
  {s | s ∈ Ico t τ ∧ lapSq (u s) < stretching (u s)}

lemma later_level (hD : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤)
    {t : ℝ} (t0 : 0 ≤ t) (tT : t < Tstar.toReal) (K : ℝ) :
    ∃ T, t ≤ T ∧ T < Tstar.toReal ∧ K < gradSq (u T) ∧ MildSolution 2 1 T u₀ u
      ∧ win 1 u t T ⊆ winLife u t Tstar.toReal := by
  obtain ⟨t₁, a, b, c⟩ := lifespan_grad_top hD h0 hmax htop K
  obtain ⟨m, hm⟩ : ∃ m, m = max t t₁ := ⟨_, rfl⟩
  have mlt : m < Tstar.toReal := by rw [hm]; exact max_lt tT b
  have h1 : t ≤ (m + Tstar.toReal) / 2 := by
    have : t ≤ m := by rw [hm]; exact le_max_left _ _
    linarith
  have h2 : (m + Tstar.toReal) / 2 < Tstar.toReal := by linarith
  have h3 : t₁ ≤ (m + Tstar.toReal) / 2 := by
    have : t₁ ≤ m := by rw [hm]; exact le_max_right _ _
    linarith
  have T0 : 0 ≤ (m + Tstar.toReal) / 2 := t0.trans h1
  refine ⟨_, h1, h2, c _ h3 h2, hmax.mild _ T0 ((ENNReal.ofReal_lt_iff_lt_toReal T0 htop).2 h2), ?_⟩
  rintro s ⟨hs, w⟩
  rw [one_mul] at w
  exact ⟨⟨hs.1, lt_of_le_of_lt hs.2 h2⟩, w⟩

theorem winning_time_before_end (hD : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u)
    (htop : Tstar ≠ ⊤) {t : ℝ} (t0 : 0 ≤ t) (tT : t < Tstar.toReal) :
    ENNReal.ofReal (64 * π ^ 2 / 3 * (gradSq (u t) ^ 2)⁻¹) ≤ volume (winLife u t Tstar.toReal) := by
  have lim : Tendsto (fun K : ℝ => ENNReal.ofReal (64 * π ^ 2 / 3 * ((gradSq (u t) ^ 2)⁻¹ - (K ^ 2)⁻¹))) atTop
      (𝓝 (ENNReal.ofReal (64 * π ^ 2 / 3 * (gradSq (u t) ^ 2)⁻¹))) := by
    refine ENNReal.tendsto_ofReal ?_
    have z : Tendsto (fun K : ℝ => (K ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    simpa using (z.const_sub ((gradSq (u t) ^ 2)⁻¹)).const_mul (64 * π ^ 2 / 3)
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with K K0
  obtain ⟨T, tT', -, big, hu, sub⟩ := later_level hD h0 hmax htop t0 tT K
  have p := time_price one_pos hu hD h0 t0 tT'
  have inv : (gradSq (u T) ^ 2)⁻¹ ≤ (K ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos K0 2) (pow_le_pow_left₀ K0.le big.le 2)
  have fin : volume (win 1 u t T) ≠ ⊤ :=
    ((measure_mono (show win 1 u t T ⊆ Icc t T from fun s hs => hs.1)).trans_lt measure_Icc_lt_top).ne
  have le : 64 * π ^ 2 / 3 * ((gradSq (u t) ^ 2)⁻¹ - (K ^ 2)⁻¹) ≤ volume.real (win 1 u t T) := by
    have m := mul_le_mul_of_nonneg_left (le_trans (sub_le_sub_left inv _) p)
      (show (0:ℝ) ≤ 64 * π ^ 2 / 3 by positivity)
    refine m.trans (le_of_eq ?_)
    have q : π ≠ 0 := Real.pi_ne_zero
    field_simp
  refine (ENNReal.ofReal_le_ofReal le).trans ?_
  rw [measureReal_def, ENNReal.ofReal_toReal fin]
  exact measure_mono sub

theorem winning_dissipation_before_end (hD : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u)
    (htop : Tstar ≠ ⊤) {t : ℝ} (t0 : 0 ≤ t) (tT : t < Tstar.toReal) :
    ENNReal.ofReal (256 * π ^ 2 / 3 * (gradSq (u t))⁻¹)
      ≤ ∫⁻ s in winLife u t Tstar.toReal, ENNReal.ofReal (2 * gradSq (u s)) := by
  have lim : Tendsto (fun K : ℝ => ENNReal.ofReal (256 * π ^ 2 / 3 * ((gradSq (u t))⁻¹ - K⁻¹))) atTop
      (𝓝 (ENNReal.ofReal (256 * π ^ 2 / 3 * (gradSq (u t))⁻¹))) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_inv_atTop_zero.const_sub ((gradSq (u t))⁻¹)).const_mul (256 * π ^ 2 / 3)
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with K K0
  obtain ⟨T, tT', -, big, hu, sub⟩ := later_level hD h0 hmax htop t0 tT K
  have p := energy_price one_pos hu hD h0 t0 tT'
  have inv : (gradSq (u T))⁻¹ ≤ K⁻¹ := inv_anti₀ K0 big.le
  have cG : ContinuousOn (fun s => 2 * gradSq (u s)) (Icc t T) :=
    continuousOn_const.mul ((gradSq_cont hu).mono (Icc_subset_Icc t0 le_rfl))
  have i : IntegrableOn (fun s => 2 * gradSq (u s)) (win 1 u t T) :=
    cG.integrableOn_Icc.mono_set (fun s hs => hs.1)
  have le : 256 * π ^ 2 / 3 * ((gradSq (u t))⁻¹ - K⁻¹) ≤ ∫ s in win 1 u t T, 2 * gradSq (u s) := by
    have m := mul_le_mul_of_nonneg_left (le_trans (sub_le_sub_left inv _) p)
      (show (0:ℝ) ≤ 256 * π ^ 2 / 3 by positivity)
    refine m.trans (le_of_eq ?_)
    rw [integral_const_mul]
    have q : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  refine (ENNReal.ofReal_le_ofReal le).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal i
    (Eventually.of_forall fun s => mul_nonneg zero_le_two (gradSq_nn (u s)))]
  exact lintegral_mono_set sub

theorem global_of_winning_bounded (hD : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u)
    (K : ℝ) (h : ∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tstar → ∫ s in win 1 u 0 T, gradSq (u s) ^ 2 ≤ K) :
    Tstar = ⊤ := by
  by_contra htop
  have Ts : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 3 / (128 * π ^ 2 * (1:ℝ) ^ 3) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨T, T0, Tlt, big, hu, -⟩ := later_level hD h0 hmax htop le_rfl Ts
    (Real.exp (Real.log (gradSq (u 0)) + c * K))
  have p := log_price one_pos hu hD h0 le_rfl T0
  rw [← hc] at p
  have b := h T T0 ((ENNReal.ofReal_lt_iff_lt_toReal T0 htop).2 Tlt)
  have G0 : 0 < gradSq (u T) := grad_pos_along one_pos hu hD h0 ⟨T0, le_rfl⟩
  have l := Real.log_lt_log (Real.exp_pos _) big
  rw [Real.log_exp] at l
  have := mul_le_mul_of_nonneg_left b c0
  linarith

theorem winning_density (hD : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u)
    (htop : Tstar ≠ ⊤) {t A : ℝ} (t0 : 0 ≤ t) (tT : t < Tstar.toReal)
    (typeI : gradSq (u t) ^ 2 * (Tstar.toReal - t) ≤ A ^ 2) (A0 : 0 < A) :
    ENNReal.ofReal (64 * π ^ 2 / (3 * A ^ 2) * (Tstar.toReal - t)) ≤ volume (winLife u t Tstar.toReal) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (winning_time_before_end hD h0 hmax htop t0 tT)
  have hu := hmax.mild t t0 ((ENNReal.ofReal_lt_iff_lt_toReal t0 htop).2 tT)
  have G0 : 0 < gradSq (u t) := grad_pos_along one_pos hu hD h0 ⟨t0, le_rfl⟩
  have G2 : 0 < gradSq (u t) ^ 2 := pow_pos G0 2
  have k : (Tstar.toReal - t) / A ^ 2 ≤ (gradSq (u t) ^ 2)⁻¹ := by
    rw [div_le_iff₀ (pow_pos A0 2), ← div_eq_inv_mul, le_div_iff₀ G2, mul_comm]
    exact typeI
  have m := mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ 64 * π ^ 2 / 3 by positivity)
  refine le_trans (le_of_eq ?_) m
  have a := A0.ne'
  field_simp

end Jacobs.Geometry.Price
