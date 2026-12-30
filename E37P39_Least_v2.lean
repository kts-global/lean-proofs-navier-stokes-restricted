import E37P38_Endpoint_v3

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation (Data)
open Jacobs.Geometry.Transfer (total)
open Jacobs.Geometry.Converse
open scoped BigOperators Real

namespace Jacobs.Geometry.Least

structure Datum2 (a : Field) : Prop where
  h2 : InHs 2 a
  div : DivFree a
  real : IsRealField a
  mean : a 0 = 0

def Global (a : Field) : Prop := ∃ V : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T a V

def Singular (a : Field) : Prop := Datum2 a ∧ ¬ Global a

variable {a w : Field} {u : ℝ → Field} {T t : ℝ}

lemma Datum2.state (ha : Datum2 a) (hu : MildSolution 2 1 T a u) (ht : t ∈ Icc (0:ℝ) T) : Datum2 (u t) :=
  ⟨hu.inHs t ht, OpenObligations.Torus.Tao.divFreePreserved_holds 2 1 T a u hu ha.div t ht,
    OpenObligations.Torus.Tao.realPreserved_holds 2 1 T a u (by norm_num) one_pos hu ha.real t ht,
    by funext i; simp [E37P8.mean_conserved hu ht i, ha.mean]⟩

lemma Singular.state (ha : Singular a) (hu : MildSolution 2 1 T a u) (ht : t ∈ Icc (0:ℝ) T) :
    Singular (u t) := by
  refine ⟨ha.1.state hu ht, fun ⟨V, hV⟩ => ha.2 ⟨OpenObligations.Torus.Glue.glue t u V, fun S hS => ?_⟩⟩
  have g := OpenObligations.Torus.Glue.mild_glue 2 1 t S (by norm_num) a u V ht.1 hS
    (OpenObligations.Torus.Tao.mild_restrict hu ht.2) (hV S hS)
  exact OpenObligations.Torus.Tao.mild_restrict g (by linarith [ht.1])

lemma later_data (ha : Datum2 a) (hu : MildSolution 2 1 T a u) (ht : t ∈ Ioc (0:ℝ) T) : Data (u t) := by
  have d := ha.state hu ⟨ht.1.le, ht.2⟩
  exact ⟨fun r => OpenObligations.Torus.Smooth.K6_smoothing 2 1 T (by norm_num) one_pos a u hu r t ht,
    d.div, d.real, d.mean⟩

lemma exists_short (ha : Datum2 a) : ∃ b : ℝ, 0 < b ∧ ∃ u : ℝ → Field, MildSolution 2 1 b a u := by
  obtain ⟨τ, hτ, hex⟩ := OpenObligations.Torus.Local.K5_local_existence 2 1 (by norm_num) one_pos
  obtain ⟨v, hv⟩ := hex a ha.h2 ha.div
  exact ⟨_, hτ _, v, hv⟩

lemma le_at_zero {h : ℝ → ℝ} {b c : ℝ} (b0 : 0 < b) (hc : ContinuousOn h (Icc 0 b))
    (le : ∀ s ∈ Ioc (0:ℝ) b, c ≤ h s) : c ≤ h 0 := by
  have c0 : ContinuousWithinAt h (Ioc 0 b) 0 := (hc 0 (left_mem_Icc.2 b0.le)).mono Ioc_subset_Icc_self
  have ne : (𝓝[Ioc (0:ℝ) b] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc b0.ne]; exact left_mem_Icc.2 b0.le
  refine ge_of_tendsto c0 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact le s hs

lemma eq_zero_of_total (ha : InHs 2 a) (h : total a = 0) : a = 0 := by
  have s := Jacobs.Geometry.Transfer.summable_modeE ha
  funext k i
  have hk : modeE a k ≤ 0 := by
    have := s.le_tsum k (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    unfold total at h; linarith
  have h1 : ‖a k i‖ ^ 2 ≤ modeE a k :=
    Finset.single_le_sum (f := fun j => ‖a k j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : ‖a k i‖ = 0 := by nlinarith [norm_nonneg (a k i)]
  simpa using h2

lemma total_pos (ha : Singular a) : 0 < total a := by
  rcases lt_or_eq_of_le (Jacobs.Geometry.Endpoint.total_nonneg' a) with h | h
  · exact h
  exfalso
  have z : a = 0 := eq_zero_of_total ha.1.h2 h.symm
  refine ha.2 ⟨fun _ => a, fun T _ => ⟨rfl, fun _ _ => ha.1.h2, fun _ _ ε hε => ⟨1, one_pos, fun _ _ _ => ?_⟩,
    fun t _ k => ?_⟩⟩
  · rw [sub_self]; simp [hsNormSq, hsNormSqS]; exact hε
  · subst z
    have n : nonlin (0 : Field) = 0 := by funext k' i; simp [nonlin]
    have l : lerayField (0 : Field) = 0 := by
      funext k' i
      simp only [lerayField, leray]
      split_ifs <;> simp
    have e : ∀ τ : ℝ, ((fun a => (heatMult 1 (t - τ) k : ℂ) * (lerayField (nonlin (0 : Field))) k a) : Vec) = 0 := by
      intro τ; rw [n, l]; funext j; exact mul_zero _
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : Vec)) (fun τ _ => e τ), intervalIntegral.integral_zero, sub_zero]
    funext j; exact (mul_zero _).symm

lemma floor_smooth (D : Data a) (ha : Singular a) : 2048 * π ^ 4 / 3 ≤ gradSq a ^ 2 := by
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos a ha.1.h2 ha.1.div
  have htop : Tstar ≠ ⊤ := fun h => ha.2 ⟨u, fun T hT => hmax.mild T hT (h ▸ ENNReal.ofReal_lt_top)⟩
  have T0 : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  have p := Jacobs.Geometry.Centred.product_floor D (total_pos ha) hmax htop le_rfl T0
  have h0 : u 0 = a := (hmax.mild 0 le_rfl (by simpa using hmax.pos)).initial
  rw [h0] at p
  unfold Jacobs.Geometry.Centred.P1 at p
  have q := Jacobs.Geometry.Agmon.total_le_grad ha.1.h2 ha.1.mean
  have G0 : 0 ≤ gradSq a := gradSq_nn a
  have m1 := mul_le_mul_of_nonneg_right q G0
  have m2 := mul_le_mul_of_nonneg_left p.le (by positivity : (0:ℝ) ≤ 4 * π ^ 2)
  nlinarith

lemma floor_singular (ha : Singular a) : 2048 * π ^ 4 / 3 ≤ gradSq a ^ 2 := by
  obtain ⟨b, b0, u, hu⟩ := exists_short ha.1
  have h := le_at_zero (c := 2048 * π ^ 4 / 3) b0 ((gradSq_cont hu).pow 2)
    (fun s hs => floor_smooth (later_data ha.1 hu hs) (ha.state hu ⟨hs.1.le, hs.2⟩))
  simpa [hu.initial] using h

def levels : Set ℝ := gradSq '' {a | Singular a}

noncomputable def least : ℝ := sInf levels

lemma bdd : BddBelow levels := ⟨0, by rintro _ ⟨a, _, rfl⟩; exact gradSq_nn a⟩

lemma least_le (ha : Singular a) : least ≤ gradSq a := csInf_le bdd ⟨a, ha, rfl⟩

lemma least_floor (ne : levels.Nonempty) : 2048 * π ^ 4 / 3 ≤ least ^ 2 := by
  have c0 : (0:ℝ) ≤ 2048 * π ^ 4 / 3 := by positivity
  have h : Real.sqrt (2048 * π ^ 4 / 3) ≤ least := by
    refine le_csInf ne ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (Real.sqrt_le_left (gradSq_nn a)).2 (floor_singular ha)
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [Real.sq_sqrt c0] at this

lemma least_big (ne : levels.Nonempty) : 200 ≤ least := by
  have h := least_floor ne
  have l0 : 0 ≤ least := le_csInf ne (by rintro _ ⟨a, _, rfl⟩; exact gradSq_nn a)
  have π3 := Real.pi_gt_three
  have p4 : (3:ℝ) ^ 4 ≤ π ^ 4 := pow_le_pow_left₀ (by norm_num) π3.le 4
  nlinarith

lemma horizon (ha : Singular a) (hT : 0 ≤ T) (hu : MildSolution 2 1 T a u) : 2 * least * T ≤ total a := by
  obtain ⟨iG, bal⟩ := energy_identity hT one_pos hu ha.1.div ha.1.real
  have low : ∫ _t in (0:ℝ)..T, least ≤ ∫ t in (0:ℝ)..T, gradSq (u t) :=
    intervalIntegral.integral_mono_on hT intervalIntegrable_const iG fun t ht => least_le (ha.state hu ht)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at low
  have n : 0 ≤ hsNormSq 0 (u T) := OpenObligations.Torus.Fidelity.hsNormSq_nn _ _
  rw [Jacobs.Geometry.Dissipation.total_eq_hs0 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) ha.1.h2) ha.1.mean]
  nlinarith

lemma no_unit (ha : Singular a) (small : gradSq a ≤ least + 1) : ¬ ∃ u, MildSolution 2 1 1 a u := by
  rintro ⟨u, hu⟩
  have h := horizon ha zero_le_one hu
  have q := Jacobs.Geometry.Agmon.total_le_grad ha.1.h2 ha.1.mean
  have big := least_big ⟨_, a, ha, rfl⟩
  have π3 := Real.pi_gt_three
  have p2 : (9:ℝ) ≤ π ^ 2 := by nlinarith
  have m1 : 4 * π ^ 2 * (2 * least) ≤ 4 * π ^ 2 * total a :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have m2 : 9 * least ≤ π ^ 2 * least := mul_le_mul_of_nonneg_right p2 (by linarith)
  nlinarith

noncomputable def C0 : ℝ := 16 * (2 * (least + 1)) ^ 3 / (9 * π ^ 2)

lemma C0_nn (ne : levels.Nonempty) : 0 ≤ C0 := by
  have := least_big ne
  have : 0 ≤ (2 * (least + 1)) ^ 3 := pow_nonneg (by linarith) 3
  unfold C0; positivity

lemma step (D : Data a) (ha : Singular a) {τ : ℝ} (τ0 : 0 < τ) (τ1 : τ ≤ 1)
    (τB : τ * (least + 1) ^ 2 ≤ 16 * π ^ 2) (near : gradSq a ≤ least + τ) :
    ∃ b : Field, Data b ∧ Singular b ∧ gradSq b ≤ least + (1 + C0) * τ ∧ lapSq b ≤ C0 + 2 := by
  have ne : levels.Nonempty := ⟨_, a, ha, rfl⟩
  have big := least_big ne
  have c0 := C0_nn ne
  have π0 := Real.pi_pos
  set B : ℝ := least + 1 with hBdef
  have B0 : 0 < B := by rw [hBdef]; linarith
  have gB : gradSq a ≤ B := by rw [hBdef]; linarith
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos a ha.1.h2 ha.1.div
  have htop : Tstar ≠ ⊤ := fun h => ha.2 ⟨u, fun T hT => hmax.mild T hT (h ▸ ENNReal.ofReal_lt_top)⟩
  have T0 : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  have rate := Jacobs.Geometry.Agmon.lifespan_rate D (total_pos ha) hmax htop (le_rfl : (0:ℝ) ≤ 0) T0
  have h0 : u 0 = a := (hmax.mild 0 le_rfl (by simpa using hmax.pos)).initial
  rw [h0, sub_zero] at rate
  have τT : τ < Tstar.toReal := by
    by_contra hle
    rw [not_lt] at hle
    have G2 : gradSq a ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (gradSq_nn a) gB 2
    have m1 : gradSq a ^ 2 * Tstar.toReal ≤ B ^ 2 * τ := mul_le_mul G2 hle T0.le (sq_nonneg _)
    have p2 : 0 < π ^ 2 := pow_pos π0 2
    nlinarith
  have hlt : ENNReal.ofReal τ < Tstar := (ENNReal.ofReal_lt_iff_lt_toReal τ0.le htop).2 τT
  have hu : MildSolution 2 1 τ a u := hmax.mild τ τ0.le hlt
  have G2B : ∀ s ∈ Icc (0:ℝ) τ, gradSq (u s) ≤ 2 * B := by
    intro s hs
    refine E37P23.early_bound D.smooth hu D.div D.real τ0.le B0 gB hs ?_
    exact (mul_le_mul_of_nonneg_right hs.2 (sq_nonneg _)).trans τB
  have pt : ∀ s ∈ Icc (0:ℝ) τ, 2 * stretching (u s) ≤ lapSq (u s) + C0 := by
    intro s hs
    obtain ⟨a3, ad, ar⟩ := E37P20.field_facts D.smooth hu D.div D.real hs
    have m0 : u s 0 = 0 := (ha.1.state hu hs).mean
    have h := stretch_half a3 ad ar m0
    have G3 : gradSq (u s) ^ 3 ≤ (2 * B) ^ 3 := pow_le_pow_left₀ (gradSq_nn _) (G2B s hs) 3
    have m := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left G3 (by norm_num : (0:ℝ) ≤ 8))
      (by positivity : (0:ℝ) ≤ 9 * π ^ 2)
    have e : C0 = 2 * (8 * (2 * B) ^ 3 / (9 * π ^ 2)) := by unfold C0; rw [hBdef]; ring
    linarith
  have bal : ∀ s ∈ Icc (0:ℝ) τ,
      IntervalIntegrable (fun r => lapSq (u r)) volume 0 s ∧
      gradSq (u s) + ∫ r in (0:ℝ)..s, lapSq (u r) ≤ gradSq a + C0 * s := by
    intro s hs
    obtain ⟨iH, iS, b⟩ := gradient_balance hs.1 one_pos (OpenObligations.Torus.Tao.mild_restrict hu hs.2) D.div D.real
    refine ⟨iH, ?_⟩
    have iS2 : ∫ r in (0:ℝ)..s, 2 * stretching (u r) ≤ ∫ r in (0:ℝ)..s, (lapSq (u r) + C0) :=
      intervalIntegral.integral_mono_on hs.1 (iS.const_mul 2) (iH.add intervalIntegrable_const)
        (fun r hr => pt r ⟨hr.1, hr.2.trans hs.2⟩)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add iH intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at iS2
    simp only [mul_one] at b
    linarith
  have mem : τ ∈ Icc (0:ℝ) τ := ⟨τ0.le, le_rfl⟩
  have low : least ≤ gradSq (u τ) := least_le (ha.state hu mem)
  have gt : ∃ s ∈ Icc (0:ℝ) τ, lapSq (u s) ≤ C0 + 2 := by
    by_contra bad
    have bad' : ∀ s ∈ Icc (0:ℝ) τ, C0 + 2 < lapSq (u s) := fun s hs =>
      lt_of_not_ge fun h => bad ⟨s, hs, h⟩
    obtain ⟨iH, b⟩ := bal τ mem
    have lower : ∫ _r in (0:ℝ)..τ, (C0 + 2) ≤ ∫ r in (0:ℝ)..τ, lapSq (u r) :=
      intervalIntegral.integral_mono_on τ0.le intervalIntegrable_const iH fun r hr => (bad' r hr).le
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at lower
    nlinarith
  obtain ⟨s, hs, hL⟩ := gt
  have Db : Data (u s) := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, hu.initial]; exact D
    · exact later_data ha.1 hu ⟨h, hs.2⟩
  refine ⟨u s, Db, ha.state hu hs, ?_, hL⟩
  obtain ⟨_, b⟩ := bal s hs
  have i0 : 0 ≤ ∫ r in (0:ℝ)..s, lapSq (u r) :=
    intervalIntegral.integral_nonneg hs.1 fun r _ => lapSq_nn _
  have m : C0 * s ≤ C0 * τ := mul_le_mul_of_nonneg_left hs.2 c0
  nlinarith

lemma near_smooth (ne : levels.Nonempty) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ a : Field, Data a ∧ Singular a ∧ gradSq a ≤ least + δ := by
  obtain ⟨_, ⟨c, hc, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne (show sInf levels < least + δ by unfold least; linarith)
  obtain ⟨b, b0, u, hu⟩ := exists_short hc.1
  have cont := (gradSq_cont hu) 0 (left_mem_Icc.2 b0.le)
  obtain ⟨d, d0, hd⟩ := Metric.continuousWithinAt_iff.1 cont (least + δ - gradSq c) (by linarith)
  set s : ℝ := min (d / 2) b with hsdef
  have s0 : 0 < s := lt_min (half_pos d0) b0
  have sb : s ≤ b := min_le_right _ _
  have sd : s < d := lt_of_le_of_lt (min_le_left _ _) (half_lt_self d0)
  have h := hd (x := s) ⟨s0.le, sb⟩ (by rw [Real.dist_eq, sub_zero, abs_of_pos s0]; exact sd)
  rw [Real.dist_eq, hu.initial] at h
  have h' := (le_abs_self _).trans h.le
  exact ⟨u s, later_data hc.1 hu ⟨s0, sb⟩, hc.state hu ⟨s0.le, sb⟩, by linarith⟩

theorem exists_least (ne : levels.Nonempty) : ∃ v : Field, Singular v ∧ gradSq v = least := by
  have big := least_big ne
  have c0 := C0_nn ne
  have π0 := Real.pi_pos
  set τ0 : ℝ := min 1 (16 * π ^ 2 / (least + 1) ^ 2) with hτ0
  have B2 : 0 < (least + 1) ^ 2 := pow_pos (by linarith) 2
  have τ00 : 0 < τ0 := lt_min one_pos (div_pos (by positivity) B2)
  set τ : ℕ → ℝ := fun n => τ0 * (1 / ((n:ℝ) + 1)) with hτ
  have τpos : ∀ n, 0 < τ n := fun n => mul_pos τ00 (by positivity)
  have τle : ∀ n, τ n ≤ τ0 := fun n => by
    refine mul_le_of_le_one_right τ00.le ?_
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have pick : ∀ n, ∃ b : Field, Data b ∧ Singular b ∧ gradSq b ≤ least + (1 + C0) * τ n ∧ lapSq b ≤ C0 + 2 := by
    intro n
    obtain ⟨a, D, ha, near⟩ := near_smooth ne (τpos n)
    refine step D ha (τpos n) ((τle n).trans (min_le_left _ _)) ?_ near
    rw [← le_div_iff₀ B2]
    exact (τle n).trans (min_le_right _ _)
  choose b Db Sb Gb Lb using pick
  obtain ⟨v, φ, hφ, v2, vd, vr, v0, conv⟩ := compact_h2 b (C0 + 2) (fun n => (Sb n).1.h2) (fun n => (Sb n).1.div)
    (fun n => (Sb n).1.real) (fun n => (Sb n).1.mean) Lb
  have dv : Datum2 v := ⟨v2, vd, vr, v0⟩
  have τlim : Tendsto (fun n => (1 + C0) * τ (φ n)) atTop (𝓝 0) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul τ0).const_mul (1 + C0)
    rw [mul_zero, mul_zero] at h
    exact h.comp hφ.tendsto_atTop
  have sdiff : ∀ n, InHs 2 (b (φ n) - v) := fun n => OpenObligations.Torus.Fidelity.inHs_sub (Sb _).1.h2 v2
  have coeff : ∀ k i, Tendsto (fun n => b (φ n) k i) atTop (𝓝 (v k i)) := by
    intro k i
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [(Sb _).1.mean, v0]; exact tendsto_const_nhds
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have s := (Real.continuous_sqrt.tendsto 0).comp conv
    rw [Real.sqrt_zero] at s
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) s
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : ‖b (φ n) k i - v k i‖ ^ 2 ≤ modeE (b (φ n) - v) k :=
      Finset.single_le_sum (f := fun j => ‖(b (φ n) - v) k j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have h2 : modeE (b (φ n) - v) k ≤ waveSq k * modeE (b (φ n) - v) k :=
      le_mul_of_one_le_left (modeE_nn _ k) (waveSq_ge_one hk)
    have h3 : waveSq k * modeE (b (φ n) - v) k ≤ gradSq (b (φ n) - v) :=
      (sum_grad (sdiff n)).le_tsum k fun j _ => mul_nonneg (waveSq_nn j) (modeE_nn _ j)
    exact h1.trans (h2.trans h3)
  have upper : gradSq v ≤ least := by
    refine (sum_grad v2).tsum_le_of_sum_le fun s => ?_
    have l : Tendsto (fun n => ∑ k ∈ s, waveSq k * modeE (b (φ n)) k) atTop (𝓝 (∑ k ∈ s, waveSq k * modeE v k)) := by
      refine tendsto_finsetSum _ fun k _ => Tendsto.const_mul _ ?_
      exact tendsto_finsetSum _ fun i _ => ((coeff k i).norm).pow 2
    have r : Tendsto (fun n => least + (1 + C0) * τ (φ n)) atTop (𝓝 least) := by
      have := τlim.const_add least
      rwa [add_zero] at this
    refine le_of_tendsto_of_tendsto' l r fun n => ?_
    exact ((sum_grad (Sb _).1.h2).sum_le_tsum s fun j _ => mul_nonneg (waveSq_nn j) (modeE_nn _ j)).trans (Gb _)
  have sing : ¬ Global v := by
    rintro ⟨V, hV⟩
    have h3 := hV 3 (by norm_num)
    have cV : ContinuousOn (fun r => Jacobs.Geometry.Near.cf 1 (V r)) (Icc 0 3) := cf_cont3 h3
    have iV : IntervalIntegrable (fun r => Jacobs.Geometry.Near.cf 1 (V r)) volume 0 3 :=
      cV.intervalIntegrable_of_Icc (by norm_num)
    set κ : ℝ := ∫ r in (0:ℝ)..3, Jacobs.Geometry.Near.cf 1 (V r) with hκdef
    obtain ⟨Bv, hBv⟩ : ∃ Bv, ∀ r ∈ Icc (0:ℝ) 3, gradSq (V r) ≤ Bv := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 3)).bddAbove_image (gradSq_cont h3)
      exact ⟨M, fun r hr' => hM ⟨r, hr', rfl⟩⟩
    have ε0 : 0 < π ^ 2 * Real.exp (-κ) := mul_pos (pow_pos π0 2) (Real.exp_pos _)
    have eε : π ^ 2 * Real.exp (-κ) * Real.exp κ = π ^ 2 := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    generalize π ^ 2 * Real.exp (-κ) = ε at ε0 eε
    obtain ⟨δ, δ0, hδ⟩ := h3.continuous 0 (left_mem_Icc.2 (by norm_num)) (ε / (16 * π ^ 2))
      (div_pos ε0 (by positivity))
    obtain ⟨σ, σ0, σ1, σδ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ σ < δ :=
      ⟨min (δ / 2) 1, lt_min (half_pos δ0) one_pos, min_le_right _ _,
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self δ0)⟩
    have σ3 : σ ∈ Icc (0:ℝ) 3 := ⟨σ0.le, σ1.trans (by norm_num)⟩
    have close : hsNormSq 2 (V σ - V 0) < ε / (16 * π ^ 2) :=
      hδ σ σ3 (by rw [sub_zero, abs_of_pos σ0]; exact σδ)
    rw [h3.initial] at close
    have aV : InHs 2 (V σ) := h3.inHs σ σ3
    have Dr : Data (V σ) := later_data dv h3 ⟨σ0, σ3.2⟩
    have near1 : gradSq (v - V σ) < ε / 4 := by
      rw [grad_sub_comm]
      have h := grad_le_hs2 (OpenObligations.Torus.Fidelity.inHs_sub aV v2)
      have e2 : 4 * π ^ 2 * (ε / (16 * π ^ 2)) = ε / 4 := by
        rw [mul_div_assoc', div_eq_div_iff (by positivity) (by norm_num)]; ring
      rw [← e2]
      exact lt_of_le_of_lt h (mul_lt_mul_of_pos_left close (by positivity))
    have ev1 : ∀ᶠ n in atTop, gradSq (b (φ n) - v) < ε / 4 := conv.eventually (gt_mem_nhds (by linarith))
    have ev2 : ∀ᶠ n in atTop, (1 + C0) * τ (φ n) < 1 := τlim.eventually (gt_mem_nhds one_pos)
    obtain ⟨n, n1, n2⟩ := (ev1.and ev2).exists
    have wH : InHs 2 (b (φ n)) := (Sb _).1.h2
    have small : gradSq (b (φ n) - V σ) * Real.exp κ < π ^ 2 * (1:ℝ) ^ 2 := by
      have t := grad_split (OpenObligations.Torus.Fidelity.inHs_sub wH aV)
        (OpenObligations.Torus.Fidelity.inHs_sub wH v2)
      rw [sub_sub_sub_cancel_left] at t
      have lt : gradSq (b (φ n) - V σ) < ε := by linarith
      rw [one_pow, mul_one, ← eε]
      exact mul_lt_mul_of_pos_right lt (Real.exp_pos _)
    have hU' : MildSolution 2 1 1 (V σ) (fun r => V (σ + r)) :=
      OpenObligations.Torus.Tao.mild_restrict
        (OpenObligations.Torus.Restart.mild_restart 2 1 3 (by norm_num) _ _ h3 σ σ3) (by linarith)
    have hκ' : ∀ r ∈ Icc (0:ℝ) 1, ∫ x in (0:ℝ)..r, Jacobs.Geometry.Near.cf 1 (V (σ + x)) ≤ κ := by
      intro r hr'
      have e := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := r)
        (fun x => Jacobs.Geometry.Near.cf 1 (V x)) σ
      simp only [add_zero] at e
      rw [e, hκdef]
      exact intervalIntegral.integral_mono_interval σ0.le (by linarith [hr'.1]) (by linarith [hr'.2])
        (Eventually.of_forall fun x => cf_nonneg one_pos _) iV
    have hB' : ∀ s ∈ Icc (0:ℝ) 1, gradSq (V (σ + s)) ≤ Bv := fun s hs =>
      hBv _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨y, hy, -⟩ := near_finite one_pos (Db (φ n)) Dr zero_le_one hU' hκ' hB' small
    exact no_unit (Sb (φ n)) (by linarith [Gb (φ n)]) ⟨y, hy⟩
  have sv : Singular v := ⟨dv, sing⟩
  exact ⟨v, sv, le_antisymm upper (least_le sv)⟩

theorem sharp_bound (ha : Singular w) (hmin : ∀ a, Singular a → gradSq w ≤ gradSq a) :
    lapSq w ≤ gradSq w ^ 3 / (9 * π ^ 2) := by
  have π0 := Real.pi_pos
  obtain ⟨b, b0, u, hu⟩ := exists_short ha.1
  set h : ℝ → ℝ := fun s => lapSq (u s) - gradSq (u s) ^ 3 / (9 * π ^ 2) with hh
  have hc : ContinuousOn h (Icc 0 b) := (lapSq_cont hu).sub (((gradSq_cont hu).pow 3).div_const _)
  have neg : ∀ t ∈ Ioc (0:ℝ) b, ∫ s in (0:ℝ)..t, h s ≤ 0 := by
    intro t ht
    have hut : MildSolution 2 1 t w u := OpenObligations.Torus.Tao.mild_restrict hu ht.2
    obtain ⟨iH, iS, bal⟩ := gradient_balance ht.1.le one_pos hut ha.1.div ha.1.real
    have up : gradSq w ≤ gradSq (u t) := hmin _ (ha.state hu ⟨ht.1.le, ht.2⟩)
    have iG : IntervalIntegrable (fun s => gradSq (u s) ^ 3 / (36 * π ^ 2)) volume 0 t :=
      (((gradSq_cont hut).pow 3).div_const _).intervalIntegrable_of_Icc ht.1.le
    have pt : ∀ s ∈ Ioo (0:ℝ) t, stretching (u s) ≤ 3 / 4 * lapSq (u s) + gradSq (u s) ^ 3 / (36 * π ^ 2) := by
      intro s hs
      have sb : s ∈ Ioc (0:ℝ) b := ⟨hs.1, hs.2.le.trans ht.2⟩
      have D := later_data ha.1 hu sb
      have he := total_pos (ha.state hu ⟨sb.1.le, sb.2⟩)
      have x := Jacobs.Geometry.Agmon.excess_sharp (f := u s) ⟨D.smooth 3, D.div, D.real, D.mean⟩ he
        (ν := 3 / 4) (by norm_num)
      have e : 3 * gradSq (u s) ^ 3 / (256 * π ^ 2 * (3 / 4) ^ 3) = gradSq (u s) ^ 3 / (36 * π ^ 2) := by
        have p : π ≠ 0 := Real.pi_ne_zero
        field_simp
        ring
      linarith
    have iR : IntervalIntegrable (fun s => 3 / 4 * lapSq (u s) + gradSq (u s) ^ 3 / (36 * π ^ 2)) volume 0 t :=
      (iH.const_mul _).add iG
    have m := intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le iS iR pt
    rw [intervalIntegral.integral_add (iH.const_mul _) iG, intervalIntegral.integral_const_mul] at m
    have e : ∫ s in (0:ℝ)..t, h s
        = (∫ s in (0:ℝ)..t, lapSq (u s)) - 4 * ∫ s in (0:ℝ)..t, gradSq (u s) ^ 3 / (36 * π ^ 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub iH (iG.const_mul 4)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hh]
      have p : π ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    simp only [mul_one] at bal
    linarith
  have h0 : h 0 ≤ 0 := by
    by_contra pos
    rw [not_le] at pos
    have cont := hc 0 (left_mem_Icc.2 b0.le)
    obtain ⟨d, d0, hd⟩ := Metric.continuousWithinAt_iff.1 cont (h 0) pos
    set t : ℝ := min (d / 2) b with htdef
    have t0 : 0 < t := lt_min (half_pos d0) b0
    have tb : t ≤ b := min_le_right _ _
    have td : t < d := lt_of_le_of_lt (min_le_left _ _) (half_lt_self d0)
    have big : ∀ s ∈ Icc (0:ℝ) t, 0 < h s := by
      intro s hs
      have q := hd (x := s) ⟨hs.1, hs.2.trans tb⟩ (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact lt_of_le_of_lt hs.2 td)
      rw [Real.dist_eq, abs_lt] at q
      linarith [q.1]
    have ip : 0 < ∫ s in (0:ℝ)..t, h s :=
      intervalIntegral.integral_pos t0 (hc.mono (Icc_subset_Icc le_rfl tb))
        (fun s hs => (big s ⟨hs.1.le, hs.2⟩).le) ⟨0, left_mem_Icc.2 t0.le, pos⟩
    linarith [neg t ⟨t0, tb⟩]
  simp only [hh, hu.initial] at h0
  linarith

lemma levels_nonempty (h : ¬ Clay.NavierStokes.StatementB) : levels.Nonempty := by
  obtain ⟨u₀, hD, -, Tstar, u, htop, hmax, -, -⟩ := Jacobs.Geometry.Classical.one_solution_of_not_statementB h
  refine ⟨_, u₀, ⟨⟨hD.smooth 2, hD.div, hD.real, hD.mean⟩, ?_⟩, rfl⟩
  rintro ⟨V, hV⟩
  have hlt : Tstar < ENNReal.ofReal (Tstar.toReal + 1) := by
    rw [ENNReal.lt_ofReal_iff_toReal_lt htop]; linarith
  have T1 : 0 ≤ Tstar.toReal + 1 := by have := ENNReal.toReal_nonneg (a := Tstar); linarith
  refine hmax.maximal _ V hlt ⟨hV _ T1, fun t t0 tT => ?_⟩
  exact OpenObligations.Torus.Restart.K5_uniqueness 2 1 t (by norm_num) one_pos u₀ V u (hV t t0)
    (hmax.mild t t0 tT) t ⟨t0, le_rfl⟩

theorem statementB_iff_all_global : Clay.NavierStokes.StatementB ↔ ∀ a : Field, Datum2 a → Global a := by
  constructor
  · intro h a ha
    exact global_of_H2 (Jacobs.Geometry.Classical.statementB_iff_globalRegularity.1 h) ha.h2 ha.div ha.real ha.mean
  · intro h
    by_contra hb
    obtain ⟨_, a, ha, -⟩ := levels_nonempty hb
    exact ha.2 (h a ha.1)

theorem least_singular_datum (h : ¬ Clay.NavierStokes.StatementB) :
    ∃ w : Field, Singular w ∧
      (∀ a : Field, Datum2 a → gradSq a < gradSq w → Global a) ∧
      lapSq w ≤ gradSq w ^ 3 / (9 * π ^ 2) ∧
      2048 * π ^ 4 / 3 ≤ gradSq w ^ 2 ∧
      (∀ (T : ℝ) (u : ℝ → Field), 0 ≤ T → MildSolution 2 1 T w u →
        gradSq w ≤ gradSq (u T) ∧ 2 * gradSq w * T ≤ total w ∧ T ≤ 1 / (8 * π ^ 2)) := by
  have π0 := Real.pi_pos
  have ne := levels_nonempty h
  obtain ⟨w, sw, gw⟩ := exists_least ne
  have hmin : ∀ a, Singular a → gradSq w ≤ gradSq a := fun a ha => gw ▸ least_le ha
  refine ⟨w, sw, fun a ha lt => ?_, sharp_bound sw hmin, floor_singular sw, fun T u hT hu => ?_⟩
  · by_contra ng
    exact absurd (hmin a ⟨ha, ng⟩) (not_le.2 lt)
  have k1 : gradSq w ≤ gradSq (u T) := hmin _ (sw.state hu ⟨hT, le_rfl⟩)
  have k2 : 2 * gradSq w * T ≤ total w := gw ▸ horizon sw hT hu
  refine ⟨k1, k2, ?_⟩
  have q := Jacobs.Geometry.Agmon.total_le_grad sw.1.h2 sw.1.mean
  have big : 200 ≤ gradSq w := gw ▸ least_big ne
  have m := mul_le_mul_of_nonneg_left k2 (by positivity : (0:ℝ) ≤ 4 * π ^ 2)
  rw [le_div_iff₀ (by positivity)]
  have f : gradSq w * (T * (8 * π ^ 2)) ≤ gradSq w * 1 := by nlinarith
  exact le_of_mul_le_mul_left f (by linarith)

end Jacobs.Geometry.Least

#print axioms Jacobs.Geometry.Least.exists_least
#print axioms Jacobs.Geometry.Least.sharp_bound
#print axioms Jacobs.Geometry.Least.least_singular_datum
#print axioms Jacobs.Geometry.Least.statementB_iff_all_global
