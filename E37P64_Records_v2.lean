import E37P41_HighSelf_v1

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon
open Jacobs.Geometry.HighSelf
open scoped BigOperators Real Topology

namespace Jacobs.Geometry.Records

noncomputable section

variable {T' : ℝ} {u₀ : Field} {u : ℝ → Field}

lemma shifted_sq_le {F : Mode → ℝ} (sF : Summable fun k => F k ^ 2) (k : Mode) (s : Finset Mode) :
    ∑ j ∈ s, F (k - j) ^ 2 ≤ ∑' m, F m ^ 2 := by
  have inj : Set.InjOn (fun j : Mode => k - j) s := fun a _ b _ h => sub_right_injective h
  rw [← Finset.sum_image (f := fun m => F m ^ 2) inj]
  exact sF.sum_le_tsum _ fun _ _ => sq_nonneg _

lemma conv_le {F G : Mode → ℝ} (F0 : ∀ k, 0 ≤ F k) (G0 : ∀ k, 0 ≤ G k) (sF : Summable fun k => F k ^ 2)
    (sG : Summable fun k => G k ^ 2) (k : Mode) :
    Summable (fun j => F j * G (k - j)) ∧
      ∑' j, F j * G (k - j) ≤ Real.sqrt (∑' j, F j ^ 2) * Real.sqrt (∑' j, G j ^ 2) := by
  have bound : ∀ s : Finset Mode,
      ∑ j ∈ s, F j * G (k - j) ≤ Real.sqrt (∑' j, F j ^ 2) * Real.sqrt (∑' j, G j ^ 2) := by
    intro s
    refine (Real.sum_mul_le_sqrt_mul_sqrt s F fun j => G (k - j)).trans ?_
    exact mul_le_mul (Real.sqrt_le_sqrt (sF.sum_le_tsum s fun _ _ => sq_nonneg _))
      (Real.sqrt_le_sqrt (shifted_sq_le sG k s)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have nn : ∀ j, 0 ≤ F j * G (k - j) := fun j => mul_nonneg (F0 _) (G0 _)
  exact ⟨summable_of_sum_le nn bound, Real.tsum_le_of_sum_le nn bound⟩

lemma sq_em {f : Field} (h : InHs 2 f) : Summable (fun k => em f k ^ 2) ∧ ∑' k, em f k ^ 2 = total f :=
  ⟨(summable_modeE h).congr fun k => (em_sq f k).symm, tsum_congr fun k => em_sq f k⟩

lemma moved {a : Field} (ha : DivFree a) (k j : Mode) :
    ∑ i, a j i * (((k - j) i : ℤ) : ℂ) = ∑ i, a j i * ((k i : ℤ) : ℂ) := by
  have z : ∑ i, a j i * ((j i : ℤ) : ℂ) = 0 := by
    rw [← ha j]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e : ∀ i, a j i * (((k - j) i : ℤ) : ℂ) = a j i * ((k i : ℤ) : ℂ) - a j i * ((j i : ℤ) : ℂ) := fun i => by
    simp only [Pi.sub_apply, Int.cast_sub]; ring
  simp only [e, Finset.sum_sub_distrib, z, sub_zero]

lemma tri3_far {a : Field} (ha : DivFree a) (b c : Field) (k j : Mode) :
    ‖tri3 a b c (k, j)‖ ≤ em a j * Real.sqrt (modeSq k) * (em c k * em b (k - j)) := by
  have d : ‖∑ i, a j i * ((k i : ℤ) : ℂ)‖ ≤ em a j * Real.sqrt (modeSq k) := by
    refine (norm_sum_le _ _).trans ?_
    have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖a j i‖) (fun i => |((k i : ℤ) : ℝ)|)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [norm_mul, Complex.norm_intCast]))
      (cs.trans (le_of_eq ?_))
    unfold HighSelf.em modeE modeSq
    simp only [sq_abs]
  have u1 : tri3 a b c (k, j) = ∑ x, star (c k x) * ((∑ i, a j i * ((k i : ℤ) : ℂ)) * b (k - j) x) := by
    unfold tri3
    refine Finset.sum_congr rfl fun x _ => ?_
    show star (c k x) * ((∑ i, a j i * (((k - j) i : ℤ) : ℂ)) * b (k - j) x) = _
    rw [moved ha k j]
  have s : ‖tri3 a b c (k, j)‖ ≤ ‖∑ i, a j i * ((k i : ℤ) : ℂ)‖ * (em c k * em b (k - j)) := by
    rw [u1]
    refine (norm_sum_le _ _).trans ?_
    have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖c k x‖) (fun x => ‖b (k - j) x‖)
    have e : ∀ x : Fin 3, ‖star (c k x) * ((∑ i, a j i * ((k i : ℤ) : ℂ)) * b (k - j) x)‖
        = ‖∑ i, a j i * ((k i : ℤ) : ℂ)‖ * (‖c k x‖ * ‖b (k - j) x‖) := fun x => by
      rw [norm_mul, norm_mul, norm_star]; ring
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left cs (norm_nonneg _)
  exact s.trans (mul_le_mul_of_nonneg_right d (mul_nonneg (em_nn _ _) (em_nn _ _)))

lemma transfer_le {f : Field} (h : InHs 2 f) (k : Mode) {B : Mode → ℝ} (sB : Summable B) {C : ℝ}
    (hB : ∑' j, B j ≤ C) (le : ∀ j, ‖tri3 f f f (k, j)‖ * (2 * π) ≤ B j) : |transfer f k| ≤ C := by
  rw [transfer_tri h k]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, HighSelf.norm_two_pi_I]
  have t : ‖∑' j, tri3 f f f (k, j)‖ ≤ (∑' j, B j) / (2 * π) :=
    tsum_of_norm_bounded (sB.hasSum.div_const (2 * π)) fun j => (le_div_iff₀ (by positivity)).2 (le j)
  have this := mul_le_mul_of_nonneg_left t (by positivity : (0:ℝ) ≤ 2 * π)
  rw [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)] at this
  exact this.trans hB

lemma transfer_far {f : Field} (h : InHs 2 f) (hd : DivFree f) (k : Mode) :
    |transfer f k| ≤ be f k * total f := by
  obtain ⟨se, ee⟩ := sq_em h
  obtain ⟨sc, c⟩ := conv_le (em_nn f) (em_nn f) se se k
  rw [ee, Real.mul_self_sqrt (HighSelf.total_nn f)] at c
  refine transfer_le h k (B := fun j => be f k * (em f j * em f (k - j))) (sc.mul_left _) ?_ fun j => ?_
  · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left c (be_nn _ _)
  · have this := mul_le_mul_of_nonneg_right (tri3_far hd f f k j) (by positivity : (0:ℝ) ≤ 2 * π)
    refine this.trans (le_of_eq ?_)
    unfold be; rw [rho_eq]; ring

lemma transfer_near {f : Field} (h : InHs 2 f) (k : Mode) :
    |transfer f k| ≤ em f k * (Real.sqrt (total f) * Real.sqrt (gradSq f)) := by
  obtain ⟨se, ee⟩ := sq_em h
  obtain ⟨sb, eb⟩ := sum_be_sq h
  obtain ⟨sc, c⟩ := conv_le (em_nn f) (be_nn f) se sb k
  rw [ee, eb] at c
  refine transfer_le h k (B := fun j => em f k * (em f j * be f (k - j))) (sc.mul_left _) ?_ fun j => ?_
  · rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left c (em_nn _ _)
  · have this := mul_le_mul_of_nonneg_right (tri3_le f f f k j) (by positivity : (0:ℝ) ≤ 2 * π)
    refine this.trans (le_of_eq ?_)
    unfold be; rw [rho_eq]; ring

lemma card_le {Λ : ℝ} (hΛ : 0 ≤ Λ) : (((lowSet Λ).erase 0).card : ℝ) ≤ Λ ^ 3 / 9 := by
  have this := card_low Λ
  rwa [abs_of_nonneg hΛ] at this

lemma rho_le_of_low {Λ : ℝ} (hΛ : 0 ≤ Λ) {k : Mode} (hk : k ∈ (lowSet Λ).erase 0) : rho k ≤ Λ := by
  have h := mem_lowSet.1 (Finset.mem_of_mem_erase hk)
  rw [← rho_sq] at h
  exact (pow_le_pow_iff_left₀ (rho_nn _) hΛ two_ne_zero).1 h

lemma low_moment {f : Field} (h : InHs 2 f) {Λ : ℝ} (hΛ : 0 ≤ Λ) (n : ℕ) :
    ∑ k ∈ (lowSet Λ).erase 0, rho k ^ n * em f k
      ≤ Real.sqrt (Λ ^ 3 / 9 * Λ ^ (2 * n)) * Real.sqrt (total f) := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt ((lowSet Λ).erase 0) (fun k => rho k ^ n) (em f)).trans ?_
  refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · have a : ∑ k ∈ (lowSet Λ).erase 0, (rho k ^ n) ^ 2 ≤ ∑ _k ∈ (lowSet Λ).erase 0, Λ ^ (2 * n) :=
      Finset.sum_le_sum fun k hk => by
        rw [← pow_mul, mul_comm n 2]
        exact pow_le_pow_left₀ (rho_nn _) (rho_le_of_low hΛ hk) _
    refine a.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_le hΛ) (pow_nonneg hΛ _)
  · rw [Finset.sum_congr rfl fun k _ => em_sq f k]
    exact low_sum_le h _

theorem low_far {f : Field} (h : InHs 2 f) (hd : DivFree f) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    |∑ k ∈ lowSet Λ, waveSq k * transfer f k| ≤ 1 / 3 * Real.sqrt (Λ ^ 9 * total f) * total f := by
  have w0 : waveSq (0 : Mode) = 0 := by simp [waveSq, modeSq]
  rw [← Finset.sum_erase (lowSet Λ) (f := fun k => waveSq k * transfer f k) (a := 0) (by simp [w0])]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have each : ∀ k ∈ (lowSet Λ).erase 0, |waveSq k * transfer f k| ≤ (rho k ^ 3 * em f k) * total f := by
    intro k _
    have w := OpenObligations.Torus.Energy.waveSq_nn k
    rw [abs_mul, abs_of_nonneg w]
    refine (mul_le_mul_of_nonneg_left (transfer_far h hd k) w).trans (le_of_eq ?_)
    rw [← rho_sq]; unfold be; ring
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ((low_moment h hΛ 3).trans (le_of_eq ?_)) (HighSelf.total_nn f)
  have e : Λ ^ 3 / 9 * Λ ^ (2 * 3) = Λ ^ 9 / 3 ^ 2 := by ring
  rw [e, Real.sqrt_div (pow_nonneg hΛ 9), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3),
    Real.sqrt_mul (pow_nonneg hΛ 9)]
  ring

theorem low_near {f : Field} (h : InHs 2 f) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    |∑ k ∈ lowSet Λ, waveSq k * transfer f k|
      ≤ 1 / 3 * Real.sqrt (Λ ^ 7 * total f) * (Real.sqrt (total f) * Real.sqrt (gradSq f)) := by
  have w0 : waveSq (0 : Mode) = 0 := by simp [waveSq, modeSq]
  rw [← Finset.sum_erase (lowSet Λ) (f := fun k => waveSq k * transfer f k) (a := 0) (by simp [w0])]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have each : ∀ k ∈ (lowSet Λ).erase 0, |waveSq k * transfer f k|
      ≤ (rho k ^ 2 * em f k) * (Real.sqrt (total f) * Real.sqrt (gradSq f)) := by
    intro k _
    have w := OpenObligations.Torus.Energy.waveSq_nn k
    rw [abs_mul, abs_of_nonneg w]
    refine (mul_le_mul_of_nonneg_left (transfer_near h k) w).trans (le_of_eq ?_)
    rw [← rho_sq]; ring
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ((low_moment h hΛ 2).trans (le_of_eq ?_))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have e : Λ ^ 3 / 9 * Λ ^ (2 * 2) = Λ ^ 7 / 3 ^ 2 := by ring
  rw [e, Real.sqrt_div (pow_nonneg hΛ 7), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3),
    Real.sqrt_mul (pow_nonneg hΛ 7)]
  ring

lemma grad_sq_le {f : Field} (h : InHs 2 f) : gradSq f ^ 2 ≤ total f * lapSq f := by
  have sH := (lap_split h).summable
  have sG := summable_grad h
  have sE := summable_modeE h
  have q : ∀ s : ℝ, 0 ≤ lapSq f - 2 * s * gradSq f + s ^ 2 * total f := by
    intro s
    have e : lapSq f - 2 * s * gradSq f + s ^ 2 * total f = ∑' k, (waveSq k - s) ^ 2 * modeE f k := by
      unfold lapSq gradSq total
      rw [← tsum_mul_left, ← tsum_mul_left, ← sH.tsum_sub (sG.mul_left (2 * s)),
        ← (sH.sub (sG.mul_left (2 * s))).tsum_add (sE.mul_left (s ^ 2))]
      exact tsum_congr fun k => by ring
    rw [e]; exact tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (modeE_nn f k)
  have d := discrim_le_zero (a := total f) (b := -(2 * gradSq f)) (c := lapSq f) fun s => by
    have := q s; nlinarith
  unfold discrim at d; nlinarith

theorem static_near_balance {f : Field} (c : Cls f) {g K M L : ℝ} (hg : 0 < g) (hK : 0 < K) (hL : 0 ≤ L)
    (eG : gradSq f = K * g) (hM : total f * g ≤ M) (rec : lapSq f ≤ stretching f) :
    lapSq f * (1 - 4 / 3 * Real.sqrt (L ^ 5 * M ^ 3) / K - 1 / 3 * Real.sqrt (L ^ 9 * M ^ 5) / K ^ 2)
      ≤ stretching (highF (L * g) f) := by
  have e0 := HighSelf.total_nn f
  have M0 : 0 ≤ M := (mul_nonneg e0 hg.le).trans hM
  have Λ0 : 0 ≤ L * g := mul_nonneg hL hg.le
  have H0 : 0 ≤ lapSq f := tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (modeE_nn f k)
  have Hlow : K ^ 2 * g ^ 3 ≤ M * lapSq f := by
    have a := grad_sq_le c.h2
    rw [eG] at a
    have b := mul_le_mul_of_nonneg_right a hg.le
    have d := mul_le_mul_of_nonneg_right hM H0
    nlinarith
  have c1 : Real.sqrt ((L * g) ^ 5 * total f) * (K * g) ≤ Real.sqrt (L ^ 5 * M ^ 3) / K * lapSq f := by
    refine (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hK.le hg.le))
      (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hK.le) H0) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow (Real.sqrt _ / K), div_pow,
      Real.sq_sqrt (mul_nonneg (pow_nonneg Λ0 5) e0),
      Real.sq_sqrt (mul_nonneg (pow_nonneg hL 5) (pow_nonneg M0 3)),
      div_mul_eq_mul_div, le_div_iff₀ (pow_pos hK 2)]
    have s := pow_le_pow_left₀ (mul_nonneg (sq_nonneg K) (pow_nonneg hg.le 3)) Hlow 2
    have t := mul_le_mul_of_nonneg_left s (mul_nonneg (pow_nonneg hL 5) M0)
    have v := mul_le_mul_of_nonneg_left hM
      (mul_nonneg (mul_nonneg (pow_nonneg hL 5) (pow_nonneg hK.le 4)) (pow_nonneg hg.le 6))
    nlinarith [t, v]
  have c2 : Real.sqrt ((L * g) ^ 9 * total f) * total f
      ≤ Real.sqrt (L ^ 9 * M ^ 5) / K ^ 2 * lapSq f := by
    refine (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) e0)
      (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg K)) H0) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow (Real.sqrt _ / K ^ 2), div_pow,
      Real.sq_sqrt (mul_nonneg (pow_nonneg Λ0 9) e0),
      Real.sq_sqrt (mul_nonneg (pow_nonneg hL 9) (pow_nonneg M0 5)),
      div_mul_eq_mul_div, le_div_iff₀ (pow_pos (pow_pos hK 2) 2)]
    have s := pow_le_pow_left₀ (mul_nonneg (sq_nonneg K) (pow_nonneg hg.le 3)) Hlow 2
    have t := mul_le_mul_of_nonneg_left s (mul_nonneg (pow_nonneg hL 9) (pow_nonneg M0 3))
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg e0 hg.le) hM 3)
      (mul_nonneg (mul_nonneg (pow_nonneg hL 9) (pow_nonneg hK.le 4)) (pow_nonneg hg.le 6))
    nlinarith [t, v]
  have A := (le_abs_self _).trans (low_leg_bound c.h3 c.div c.real c.mean Λ0)
  have B := neg_le_of_abs_le (low_far c.h2 c.div Λ0)
  unfold highProd at A
  rw [eG] at A
  have k1 := mul_le_mul_of_nonneg_left c1 (by norm_num : (0:ℝ) ≤ 4 / 3)
  have k2 := mul_le_mul_of_nonneg_left c2 (by norm_num : (0:ℝ) ≤ 1 / 3)
  have e : lapSq f * (1 - 4 / 3 * Real.sqrt (L ^ 5 * M ^ 3) / K - 1 / 3 * Real.sqrt (L ^ 9 * M ^ 5) / K ^ 2)
      = lapSq f - 4 / 3 * (Real.sqrt (L ^ 5 * M ^ 3) / K * lapSq f)
        - 1 / 3 * (Real.sqrt (L ^ 9 * M ^ 5) / K ^ 2 * lapSq f) := by ring
  rw [e]
  nlinarith [A, B, k1, k2, rec]

lemma left_slope {φ : ℝ → ℝ} {d t1 t2 : ℝ} (h : t1 < t2) (hd : HasDerivAt φ d t2)
    (le : ∀ t ∈ Ioo t1 t2, φ t ≤ φ t2) : 0 ≤ d := by
  have s : Tendsto (slope φ t2) (𝓝[<] t2) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  refine ge_of_tendsto s ?_
  filter_upwards [Ioo_mem_nhdsLT h] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [le t ht]) (by linarith [ht.2])

theorem first_record (hu : MildSolution 2 1 T' u₀ u) (hD : Data u₀) {s K M : ℝ} (hs0 : 0 ≤ s) (hsT : s < T')
    (hg : 0 < gradSq (u 0)) (hK : 1 < K) (hM : total (u 0) * gradSq (u 0) ≤ M)
    (top : K * gradSq (u 0) ≤ gradSq (u s)) :
    ∃ t ∈ Ioc (0:ℝ) s, gradSq (u t) = K * gradSq (u 0) ∧ total (u t) * gradSq (u 0) ≤ M ∧
      lapSq (u t) ≤ stretching (u t) := by
  have cont : ContinuousOn (fun t => gradSq (u t)) (Icc 0 s) :=
    (gradSq_cont hu).mono (Icc_subset_Icc le_rfl hsT.le)
  obtain ⟨t1, t2, a1, a12, a2, e1, e2, band⟩ :=
    first_times (φ := fun t => gradSq (u t)) (g := gradSq (u 0)) (K := K) hs0 cont rfl hg.le hK.le top
  have lt : t1 < t2 := by
    rcases lt_or_eq_of_le a12 with h | h
    · exact h
    · rw [h] at e1
      have this : gradSq (u 0) = K * gradSq (u 0) := e1.symm.trans e2
      nlinarith
  have inn : t2 ∈ Ioo (0:ℝ) T' := ⟨lt_of_le_of_lt a1 lt, lt_of_le_of_lt a2 hsT⟩
  have d := left_slope lt (gradSq_deriv one_pos hu hD inn) fun t ht => by
    show gradSq (u t) ≤ gradSq (u t2)
    rw [e2]; exact (band t ⟨ht.1.le, ht.2.le⟩).2
  have en : total (u t2) ≤ total (u 0) := by
    have a := energy_between one_pos hu hD le_rfl inn.1.le (a2.trans hsT.le)
    have nn : 0 ≤ ∫ x in (0:ℝ)..t2, gradSq (u x) :=
      intervalIntegral.integral_nonneg inn.1.le fun x _ => gradSq_nn _
    linarith
  exact ⟨t2, ⟨inn.1, a2⟩, e2, (mul_le_mul_of_nonneg_right en hg.le).trans hM, by linarith⟩

theorem record_near_balance (hu : MildSolution 2 1 T' u₀ u) (hD : Data u₀) {s K M : ℝ} (hs0 : 0 ≤ s)
    (hsT : s < T') (hg : 0 < gradSq (u 0)) (hK : 1 < K) (hM : total (u 0) * gradSq (u 0) ≤ M)
    (top : K * gradSq (u 0) ≤ gradSq (u s)) :
    ∃ t ∈ Ioc (0:ℝ) s, gradSq (u t) = K * gradSq (u 0) ∧ ∀ L : ℝ, 0 ≤ L →
      lapSq (u t) * (1 - 4 / 3 * Real.sqrt (L ^ 5 * M ^ 3) / K - 1 / 3 * Real.sqrt (L ^ 9 * M ^ 5) / K ^ 2)
        ≤ stretching (highF (L * gradSq (u 0)) (u t)) := by
  obtain ⟨t, ht, eG, hm, rec⟩ := first_record hu hD hs0 hsT hg hK hM top
  have c := cls_along one_pos hu hD (t := t) ⟨ht.1.le, ht.2.trans hsT.le⟩
  exact ⟨t, ht, eG, fun L hL => static_near_balance c hg (one_pos.trans hK) hL eG hm rec⟩

lemma grad_between (hu : MildSolution 2 1 T' u₀ u) (hD : Data u₀) {t1 t2 : ℝ} (h1 : 0 ≤ t1) (h12 : t1 ≤ t2)
    (h2 : t2 ≤ T') :
    IntervalIntegrable (fun t => stretching (u t)) volume t1 t2 ∧
    gradSq (u t2) + 2 * ∫ t in t1..t2, lapSq (u t)
      = gradSq (u t1) + 2 * ∫ t in t1..t2, stretching (u t) := by
  have uA : MildSolution 2 1 t1 u₀ u := mild_horizon hu (h12.trans h2)
  have uB : MildSolution 2 1 t2 u₀ u := mild_horizon hu h2
  obtain ⟨iH1, iS1, b1⟩ := gradient_balance h1 one_pos uA hD.div hD.real
  obtain ⟨iH2, iS2, b2⟩ := gradient_balance (h1.trans h12) one_pos uB hD.div hD.real
  have s02 : uIcc t1 t2 ⊆ uIcc (0:ℝ) t2 := by
    rw [uIcc_of_le h12, uIcc_of_le (h1.trans h12)]; exact Icc_subset_Icc h1 le_rfl
  refine ⟨iS2.mono_set s02, ?_⟩
  have j1 := intervalIntegral.integral_interval_sub_left iH2 iH1
  have j2 := intervalIntegral.integral_interval_sub_left iS2 iS1
  rw [← j1, ← j2]
  linear_combination b2 - b1

lemma data_nine {e g M L : ℝ} (e0 : 0 ≤ e) (g0 : 0 ≤ g) (L0 : 0 ≤ L) (hM : e * g ≤ M) :
    Real.sqrt ((L * g) ^ 9 * e) * e * M ≤ Real.sqrt (L ^ 9 * M ^ 5) * g ^ 3 := by
  have M0 : 0 ≤ M := (mul_nonneg e0 g0).trans hM
  refine (pow_le_pow_iff_left₀ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) e0) M0)
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg g0 3)) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, mul_pow (Real.sqrt _),
    Real.sq_sqrt (mul_nonneg (pow_nonneg (mul_nonneg L0 g0) 9) e0),
    Real.sq_sqrt (mul_nonneg (pow_nonneg L0 9) (pow_nonneg M0 5))]
  have this := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg e0 g0) hM 3)
    (mul_nonneg (mul_nonneg (pow_nonneg L0 9) (pow_nonneg g0 6)) (sq_nonneg M))
  nlinarith

theorem doubling_needs_high_self (hu : MildSolution 2 1 T' u₀ u) (hD : Data u₀) {t1 t2 M L r g : ℝ}
    (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ T') (hg : 0 < g) (hr : 0 < r) (hL : 0 ≤ L)
    (a : gradSq (u t1) = r * g) (b : gradSq (u t2) = 2 * (r * g))
    (low : ∀ t ∈ Icc t1 t2, r * g ≤ gradSq (u t)) (hM : total (u t1) * g ≤ M) :
    r * g / 2 * (1 - 4 / 3 * Real.sqrt (L ^ 5 * M ^ 3) / r - 1 / 3 * Real.sqrt (L ^ 9 * M ^ 5) / r ^ 2)
      ≤ ∫ t in t1..t2, (stretching (highF (L * g) (u t)) - lapSq (u t)) := by
  have Λ0 : 0 ≤ L * g := mul_nonneg hL hg.le
  have e0 := HighSelf.total_nn (u t1)
  have sub : Icc t1 t2 ⊆ Icc (0:ℝ) T' := Icc_subset_Icc h1 h2
  have iW := (growth_needs_high_self one_pos hu hD Λ0 h1 h12 h2).1
  obtain ⟨iS, bal⟩ := grad_between hu hD h1 h12 h2
  have iH : IntervalIntegrable (fun t => lapSq (u t)) volume t1 t2 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le h12]; exact (lapSq_cont hu).mono sub
  have gi : IntervalIntegrable (fun t => gradSq (u t)) volume t1 t2 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le h12]; exact (gradSq_cont hu).mono sub
  set e1 := total (u t1) with he1
  set c5 := 4 / 3 * Real.sqrt ((L * g) ^ 5 * e1) with hc5
  set c9 := 1 / 3 * Real.sqrt ((L * g) ^ 9 * e1) * e1 with hc9
  have c50 : 0 ≤ c5 := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have c90 : 0 ≤ c9 := mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) e0
  have pt : ∀ t ∈ Icc t1 t2,
      stretching (u t) - lapSq (u t) - c9 - c5 * gradSq (u t)
        ≤ stretching (highF (L * g) (u t)) - lapSq (u t) := by
    intro t ht
    have k := cls_along one_pos hu hD (t := t) (sub ht)
    have en : total (u t) ≤ e1 := by
      have y := energy_between one_pos hu hD h1 ht.1 (ht.2.trans h2)
      have nn : 0 ≤ ∫ s in t1..t, gradSq (u s) :=
        intervalIntegral.integral_nonneg ht.1 fun s _ => gradSq_nn _
      linarith
    have A := (le_abs_self _).trans (low_leg_bound k.h3 k.div k.real k.mean Λ0)
    have B := neg_le_of_abs_le (low_far k.h2 k.div Λ0)
    unfold highProd at A
    have m5 : 4 / 3 * Real.sqrt ((L * g) ^ 5 * total (u t)) * gradSq (u t) ≤ c5 * gradSq (u t) := by
      refine mul_le_mul_of_nonneg_right ?_ (gradSq_nn _)
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left en (pow_nonneg Λ0 5))) (by norm_num)
    have m9 : 1 / 3 * Real.sqrt ((L * g) ^ 9 * total (u t)) * total (u t) ≤ c9 := by
      refine mul_le_mul ?_ en (HighSelf.total_nn _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left en (pow_nonneg Λ0 9))) (by norm_num)
    linarith
  have iL : IntervalIntegrable (fun t => stretching (u t) - lapSq (u t) - c9 - c5 * gradSq (u t)) volume t1 t2 :=
    ((iS.sub iH).sub intervalIntegrable_const).sub (gi.const_mul c5)
  have mono := intervalIntegral.integral_mono_on h12 iL (iW.sub iH) pt
  rw [intervalIntegral.integral_sub ((iS.sub iH).sub intervalIntegrable_const) (gi.const_mul c5),
    intervalIntegral.integral_sub (iS.sub iH) intervalIntegrable_const,
    intervalIntegral.integral_sub iS iH, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul] at mono
  have GB : 2 * ∫ s in t1..t2, gradSq (u s) ≤ e1 := by
    have y := energy_between one_pos hu hD h1 h12 h2
    have := HighSelf.total_nn (u t2)
    linarith
  have dur : 2 * r * g ^ 2 * (t2 - t1) ≤ M := by
    have d := duration_le hu hD (M := r * M) (g := r * g) h1 h12 h2 (mul_pos hr hg).le
      (by nlinarith [mul_le_mul_of_nonneg_left hM hr.le]) low
    have this : (2 * r * g ^ 2 * (t2 - t1)) * r ≤ M * r := by nlinarith
    exact le_of_mul_le_mul_right this hr
  have p5 : c5 * ∫ s in t1..t2, gradSq (u s) ≤ 2 / 3 * (Real.sqrt (L ^ 5 * M ^ 3) * g) := by
    have x := mul_le_mul_of_nonneg_left GB c50
    have y := (data_terms e0 hg.le hL hM).2
    rw [hc5] at x ⊢
    nlinarith
  have p9 : (t2 - t1) * c9 ≤ Real.sqrt (L ^ 9 * M ^ 5) * g / (6 * r) := by
    rw [le_div_iff₀ (by positivity)]
    have A0 : 0 ≤ Real.sqrt ((L * g) ^ 9 * e1) * e1 := mul_nonneg (Real.sqrt_nonneg _) e0
    have x := mul_le_mul_of_nonneg_left dur A0
    have y := data_nine e0 hg.le hL hM
    have z : (Real.sqrt ((L * g) ^ 9 * e1) * e1 * (2 * r * (t2 - t1))) * g ^ 2
        ≤ (Real.sqrt (L ^ 9 * M ^ 5) * g) * g ^ 2 := by nlinarith
    have w := le_of_mul_le_mul_right z (pow_pos hg 2)
    rw [hc9]
    nlinarith
  have target : r * g / 2 * (1 - 4 / 3 * Real.sqrt (L ^ 5 * M ^ 3) / r
        - 1 / 3 * Real.sqrt (L ^ 9 * M ^ 5) / r ^ 2)
      = r * g / 2 - 2 / 3 * (Real.sqrt (L ^ 5 * M ^ 3) * g) - Real.sqrt (L ^ 9 * M ^ 5) * g / (6 * r) := by
    have := hr.ne'
    field_simp <;> ring
  rw [target]
  rw [a, b] at bal
  linarith

lemma lap_le_cube {f : Field} (c : Cls f) (he : 0 < total f) (rec : lapSq f ≤ stretching f) :
    9 * π ^ 2 * lapSq f ≤ gradSq f ^ 3 := by
  have h := excess_sharp c he (ν := 3 / 4) (by norm_num)
  have e : 3 * gradSq f ^ 3 / (256 * π ^ 2 * (3 / 4 : ℝ) ^ 3) = gradSq f ^ 3 / (36 * π ^ 2) := by
    have p : π ≠ 0 := Real.pi_ne_zero
    field_simp <;> ring
  rw [e, le_div_iff₀ (by positivity)] at h
  have k := mul_le_mul_of_nonneg_right (sub_le_sub_right rec (3 / 4 * lapSq f))
    (by positivity : (0:ℝ) ≤ 36 * π ^ 2)
  nlinarith [h, k]

lemma grad_low_le {f : Field} (h : InHs 2 f) (Λ : ℝ) : gradSq (lowF Λ f) ≤ Λ ^ 2 * total f := by
  rw [grad_low_eq]
  refine (Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_right (mem_lowSet.1 hk) (modeE_nn f k)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (low_sum_le h _) (sq_nonneg _)

lemma grad_high_le {f : Field} (h : InHs 2 f) (Λ : ℝ) : Λ ^ 2 * gradSq (highF Λ f) ≤ lapSq f := by
  have sG := (summable_grad (inHs_high h Λ)).mul_left (Λ ^ 2)
  have sH := (lap_split h).summable
  have le : ∀ x, Λ ^ 2 * (waveSq x * modeE (highF Λ f) x) ≤ waveSq x ^ 2 * modeE f x := by
    intro x
    have w := OpenObligations.Torus.Energy.waveSq_nn x
    have m := mul_nonneg w (modeE_nn f x)
    rw [modeE_high]
    split_ifs with c
    · rw [mul_zero, mul_zero]; exact mul_nonneg (sq_nonneg _) (modeE_nn f x)
    · have := mul_le_mul_of_nonneg_right (not_le.1 c).le m
      nlinarith
  have this := sG.tsum_le_tsum le sH
  rw [tsum_mul_left] at this
  exact this

theorem record_band {f : Field} (c : Cls f) {g K M R Λ1 Λ2 : ℝ} (hg : 0 < g) (hK : 0 < K) (hR : 0 < R)
    (he : 0 < total f) (eG : gradSq f = K * g) (hM : total f * g ≤ M) (rec : lapSq f ≤ stretching f)
    (l1 : Λ1 ^ 2 * (R * M) ≤ K * g ^ 2) (l2 : R * (K * g) ≤ 3 * π * Λ2) :
    R * gradSq (lowF Λ1 f) ≤ gradSq f ∧ R ^ 2 * gradSq (highF Λ2 f) ≤ gradSq f := by
  have M0 : 0 < M := (mul_pos he hg).trans_le hM
  refine ⟨?_, ?_⟩
  · have a := mul_le_mul_of_nonneg_left (grad_low_le c.h2 Λ1) hR.le
    refine a.trans ?_
    rw [eG]
    have p := mul_le_mul_of_nonneg_right l1 he.le
    have q := mul_le_mul_of_nonneg_left hM (mul_pos hK hg).le
    have this : (R * (Λ1 ^ 2 * total f)) * M ≤ (K * g) * M := by nlinarith
    exact le_of_mul_le_mul_right this M0
  · have hG := grad_high_le c.h2 Λ2
    have hC := lap_le_cube c he rec
    have P0 : 0 < Λ2 := by
      have this : 0 < 3 * π * Λ2 := (mul_pos hR (mul_pos hK hg)).trans_le l2
      exact pos_of_mul_pos_right this (by positivity)
    have sq := pow_le_pow_left₀ (mul_pos hR (mul_pos hK hg)).le l2 2
    have a : 9 * π ^ 2 * Λ2 ^ 2 * (R ^ 2 * gradSq (highF Λ2 f)) ≤ 9 * π ^ 2 * Λ2 ^ 2 * gradSq f := by
      have x := mul_le_mul_of_nonneg_left hG (show 0 ≤ 9 * π ^ 2 * R ^ 2 by positivity)
      have y := mul_le_mul_of_nonneg_left hC (sq_nonneg R)
      have z := mul_le_mul_of_nonneg_right sq
        (show 0 ≤ gradSq f by rw [eG]; exact (mul_pos hK hg).le)
      rw [eG] at y z ⊢
      nlinarith [x, y, z]
    have π0 := Real.pi_pos
    exact le_of_mul_le_mul_left a (mul_pos (by positivity) (pow_pos P0 2))

theorem active_floor {f : Field} (c : Cls f) (S : Finset Mode) (supp : ∀ k ∉ S, ∀ a, f k a = 0)
    (rec : lapSq f ≤ stretching f) : gradSq f ≤ (S.card : ℝ) * total f ^ 2 := by
  have h := c.h2
  have z : ∀ k ∉ S, em f k = 0 := fun k hk => by
    unfold HighSelf.em modeE; simp [supp k hk]
  have tr : ∀ k, |transfer f k| ≤ em f k * ∑ j ∈ S, em f j * be f (k - j) := by
    intro k
    refine transfer_le h k (B := fun j => em f k * (em f j * be f (k - j))) ?_ ?_ fun j => ?_
    · exact summable_of_ne_finset_zero (s := S) fun j hj => by simp [z j hj]
    · refine le_of_eq ?_
      rw [tsum_eq_sum (s := S) (fun j hj => by simp [z j hj]), ← Finset.mul_sum]
    · have this := mul_le_mul_of_nonneg_right (tri3_le f f f k j) (by positivity : (0:ℝ) ≤ 2 * π)
      refine this.trans (le_of_eq ?_)
      unfold be; rw [rho_eq]; ring
  have s := stretching_survives c.h3 c.div c.real
  have out : ∀ k ∉ S, waveSq k * transfer f k = 0 := fun k hk => by
    have this : |transfer f k| ≤ 0 := by simpa [z k hk] using tr k
    rw [abs_nonpos_iff.1 this, mul_zero]
  have e : stretching f = ∑ k ∈ S, -(waveSq k * transfer f k) := by
    have t : ∑' k, waveSq k * transfer f k = ∑ k ∈ S, waveSq k * transfer f k := tsum_eq_sum out
    rw [Finset.sum_neg_distrib, ← t, s.tsum_eq, neg_neg]
  have up : stretching f ≤ ∑ j ∈ S, em f j * ∑ k ∈ S, (waveSq k * em f k) * be f (k - j) := by
    rw [e]
    have step : ∀ k ∈ S, -(waveSq k * transfer f k)
        ≤ ∑ j ∈ S, em f j * ((waveSq k * em f k) * be f (k - j)) := by
      intro k _
      have w := OpenObligations.Torus.Energy.waveSq_nn k
      have a := mul_le_mul_of_nonneg_left (tr k) w
      have b : -(waveSq k * transfer f k) ≤ waveSq k * |transfer f k| := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) w
      refine b.trans (a.trans (le_of_eq ?_))
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    refine (Finset.sum_le_sum step).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have H0 : 0 ≤ lapSq f := tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (modeE_nn f k)
  have G0 := gradSq_nn f
  have e0 := HighSelf.total_nn f
  have cs : ∀ j ∈ S, ∑ k ∈ S, (waveSq k * em f k) * be f (k - j)
      ≤ Real.sqrt (lapSq f) * Real.sqrt (gradSq f) := by
    intro j _
    refine (Real.sum_mul_le_sqrt_mul_sqrt S (fun k => waveSq k * em f k) fun k => be f (k - j)).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · have sH := (lap_split h).summable
      have sq1 : ∀ k, (waveSq k * em f k) ^ 2 = waveSq k ^ 2 * modeE f k := fun k => by rw [mul_pow, em_sq]
      simp only [sq1]
      exact sH.sum_le_tsum S fun k _ => mul_nonneg (sq_nonneg _) (modeE_nn f k)
    · obtain ⟨sb, eb⟩ := sum_be_sq h
      have inj : Set.InjOn (fun k : Mode => k - j) S := fun a _ b _ hab => sub_left_injective hab
      rw [← Finset.sum_image (f := fun m => be f m ^ 2) inj, ← eb]
      exact sb.sum_le_tsum _ fun _ _ => sq_nonneg _
  have P : stretching f ≤ (∑ j ∈ S, em f j) * (Real.sqrt (lapSq f) * Real.sqrt (gradSq f)) := by
    refine up.trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (cs j hj) (em_nn _ _)
  have Wsq : (∑ j ∈ S, em f j) ^ 2 ≤ (S.card : ℝ) * total f := by
    have a := sq_sum_le_card_mul_sum_sq (s := S) (f := fun j => em f j)
    refine a.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [Finset.sum_congr rfl fun j _ => em_sq f j]
    exact low_sum_le h S
  have sq := pow_le_pow_left₀ H0 (rec.trans P) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt H0, Real.sq_sqrt G0] at sq
  have key : lapSq f ≤ (∑ j ∈ S, em f j) ^ 2 * gradSq f := by
    rcases H0.eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg (sq_nonneg _) G0
    · have this : lapSq f * lapSq f ≤ ((∑ j ∈ S, em f j) ^ 2 * gradSq f) * lapSq f := by nlinarith
      exact le_of_mul_le_mul_right this h0
  rcases G0.eq_or_lt with g0 | g0
  · rw [← g0]; exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  refine le_of_mul_le_mul_right ?_ g0
  have a := (grad_sq_le h).trans (mul_le_mul_of_nonneg_left key e0)
  have b := mul_le_mul_of_nonneg_right Wsq (mul_nonneg e0 G0)
  nlinarith [a, b]

lemma concentration_balances {κ T n g h p t : ℝ} (hκ : 0 < κ) (ht : t < T) (c1 : κ * n = 2 * g)
    (c2 : g * κ = 2 * (p - h)) :
    HasDerivAt (fun s => n * Real.sqrt (2 * κ * (T - s)))
      (-(2 * ((Real.sqrt (2 * κ * (T - t)))⁻¹ * g))) t ∧
    HasDerivAt (fun s => (Real.sqrt (2 * κ * (T - s)))⁻¹ * g)
      (2 * ((Real.sqrt (2 * κ * (T - t)))⁻¹ ^ 3 * p - (Real.sqrt (2 * κ * (T - t)))⁻¹ ^ 3 * h)) t := by
  have q : 0 < 2 * κ * (T - t) := mul_pos (by positivity) (sub_pos.2 ht)
  have inner : HasDerivAt (fun s => 2 * κ * (T - s)) (-(2 * κ)) t := by
    simpa using ((hasDerivAt_id t).const_sub T).const_mul (2 * κ)
  have r := inner.sqrt q.ne'
  have s0 : Real.sqrt (2 * κ * (T - t)) ≠ 0 := (Real.sqrt_pos.2 q).ne'
  refine ⟨?_, ?_⟩
  · refine (r.const_mul n).congr_deriv ?_
    have e : n = 2 * g / κ := by rw [eq_div_iff hκ.ne']; linarith
    have := hκ.ne'
    rw [e]; field_simp <;> ring
  · refine ((r.inv s0).mul_const g).congr_deriv ?_
    have e : p = h + g * κ / 2 := by linarith
    rw [e]; field_simp <;> ring

#print axioms low_far
#print axioms low_near
#print axioms static_near_balance
#print axioms record_near_balance
#print axioms doubling_needs_high_self
#print axioms record_band
#print axioms active_floor
#print axioms concentration_balances

end

end Jacobs.Geometry.Records
