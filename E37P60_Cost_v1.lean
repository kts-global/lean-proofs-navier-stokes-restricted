import E37P60_Planes_v1

set_option linter.all false
set_option maxHeartbeats 1600000

open MeasureTheory Set Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Periodic Jacobs.Geometry.Lady Jacobs.Geometry.Agmon Jacobs.Geometry.Fluct
open Jacobs.Geometry.Slab
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Planes

open _root_.Classical

variable {f h : Field}

lemma amp_res (Q : Mode → Prop) [DecidablePred Q] (f : Field) (k : Mode) :
    amp (res Q f) k = if Q k then amp f k else 0 := by
  by_cases h : Q k
  · rw [if_pos h]; unfold amp modeE res; simp [h]
  · rw [if_neg h]; unfold amp modeE res; simp [h]

lemma amp_zero_wave (f : Field) : amp f 0 = 0 := by
  unfold amp waveSq modeSq; simp

lemma lap_sum (f : Field) (k : Mode) : waveSq k * amp f k ^ 2 = waveSq k ^ 2 * modeE f k := by
  rw [amp_sq]; ring

lemma summ_lap' (G : Good f) : Summable fun k => waveSq k * amp f k ^ 2 := by
  simpa only [lap_sum] using Jacobs.Geometry.Near.summable_lap (i2 G)

lemma tsum_lap (f : Field) : ∑' k, waveSq k * amp f k ^ 2 = lapSq f := by
  unfold lapSq; simp only [lap_sum]

lemma fin_grad (G : Good f) (F : Finset Mode) : ∑ k ∈ F, amp f k ^ 2 ≤ gradSq f := by
  rw [← tsum_sq f]
  exact (summ_sq G).sum_le_tsum _ fun _ _ => sq_nonneg _

lemma fin_lap (G : Good f) (F : Finset Mode) : ∑ k ∈ F, waveSq k * amp f k ^ 2 ≤ lapSq f := by
  rw [← tsum_lap f]
  exact (summ_lap' G).sum_le_tsum _ fun _ _ => mul_nonneg (waveSq_nn' _) (sq_nonneg _)

lemma abs_stretch_le (G : Good f) : |stretching f| ≤ ∑' p, X f p := by
  rw [← (stretch_hasSum G).tsum_eq, ← Real.norm_eq_abs]
  have s : Summable fun p => ‖term f p‖ := (summ_term G).norm
  refine (norm_tsum_le_tsum_norm s).trans (s.tsum_le_tsum (fun p => ?_) (summ_X G))
  rw [Real.norm_eq_abs]; exact term_le f p

lemma pure (G : Good h) (c : Plane) (hsup : ∀ k, amp h k ≠ 0 → onP c k ∧ cross (eS c) k ≠ 0) :
    ∑' p, X h p ≤ 2 * gradSq h * √(lapSq h) / √(nsq (eS c) : ℝ) := by
  have pi0 := Real.pi_pos
  have se := eS_spec c
  have E0 : (0:ℝ) < (nsq (eS c) : ℝ) := by exact_mod_cast nsq_pos se.2.1
  have EG : (nsq (eS c) : ℝ) ≤ (nsq (gS c) : ℝ) := by exact_mod_cast e_le_g c
  have Γ0 : (0:ℝ) < (nsq (gS c) : ℝ) := E0.trans_le EG
  have g0 : 0 ≤ gradSq h := by rw [← tsum_sq h]; exact tsum_nonneg fun _ => sq_nonneg _
  have h0 : 0 ≤ lapSq h := by
    rw [← tsum_lap h]; exact tsum_nonneg fun _ => mul_nonneg (waveSq_nn' _) (sq_nonneg _)
  have rhs0 : 0 ≤ 2 * gradSq h * √(lapSq h) / √(nsq (eS c) : ℝ) :=
    div_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  by_cases z : gradSq h = 0
  · have a0 : ∀ k, amp h k = 0 := by
      intro k
      have := fin_grad G {k}
      rw [Finset.sum_singleton, z] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    have : X h = fun _ => 0 := by funext p; simp [X, a0]
    rw [this, tsum_zero]; exact rhs0
  have gpos : 0 < gradSq h := lt_of_le_of_ne g0 (Ne.symm z)
  have wl : ∀ k, amp h k ≠ 0 → 4 * π ^ 2 * (nsq (gS c) : ℝ) ≤ waveSq k := by
    intro k hk
    have m := gS_min c (hsup k hk).1 (hsup k hk).2
    have mr : (nsq (gS c) : ℝ) ≤ (nsq k : ℝ) := by exact_mod_cast m
    unfold waveSq; rw [modeSq_nsq]
    exact mul_le_mul_of_nonneg_left mr (by positivity)
  have gap : 4 * π ^ 2 * (nsq (gS c) : ℝ) * gradSq h ≤ lapSq h := by
    rw [← tsum_sq h, ← tsum_lap h, ← tsum_mul_left]
    refine ((summ_sq G).mul_left _).tsum_le_tsum (fun k => ?_) (summ_lap' G)
    by_cases a : amp h k = 0
    · simp [a]
    · exact mul_le_mul_of_nonneg_right (wl k a) (sq_nonneg _)
  have hpos : 0 < lapSq h :=
    lt_of_lt_of_le (mul_pos (mul_pos (by positivity) Γ0) gpos) gap
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = √(lapSq h / gradSq h) := ⟨_, rfl⟩
  have μ0 : 0 < μ := by rw [hμ]; exact Real.sqrt_pos.2 (div_pos hpos gpos)
  have μ2 : μ ^ 2 = lapSq h / gradSq h := by rw [hμ]; exact Real.sq_sqrt (div_pos hpos gpos).le
  have μg : 2 * π * √(nsq (gS c) : ℝ) ≤ μ := by
    rw [hμ]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt Γ0.le, le_div_iff₀ gpos]
    refine le_trans (le_of_eq (by ring)) gap
  obtain ⟨w, hw⟩ : ∃ w : Mode → ℝ, w = fun k => μ ^ 2 + waveSq k := ⟨_, rfl⟩
  have w0 : ∀ k, 0 < w k := fun k => by
    rw [hw]; exact add_pos_of_pos_of_nonneg (pow_pos μ0 2) (waveSq_nn' k)
  obtain ⟨M, hM⟩ : ∃ M, M = 1 / (3 * μ ^ 2 * √(nsq (eS c) : ℝ) * √(nsq (gS c) : ℝ)) := ⟨_, rfl⟩
  have Mle : ∀ F : Finset Mode, (∀ k ∈ F, amp h k ≠ 0) → ∑ k ∈ F, 1 / (w k) ^ 2 ≤ M := by
    intro F hF
    rw [hM, hw]
    exact lattice_M c μ μ0 μg F fun k hk => hsup k (hF k hk)
  have Wle : ∀ F : Finset Mode, ∑ k ∈ F, w k * amp h k ^ 2 ≤ 2 * lapSq h := by
    intro F
    have e : ∑ k ∈ F, w k * amp h k ^ 2
        = μ ^ 2 * ∑ k ∈ F, amp h k ^ 2 + ∑ k ∈ F, waveSq k * amp h k ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, hw]
      exact Finset.sum_congr rfl fun k _ => by ring
    have a : μ ^ 2 * ∑ k ∈ F, amp h k ^ 2 ≤ lapSq h := by
      refine (mul_le_mul_of_nonneg_left (fin_grad G F) (sq_nonneg _)).trans (le_of_eq ?_)
      rw [μ2, div_mul_cancel₀ _ gpos.ne']
    have b := fin_lap G F
    rw [e]; linarith
  have num : √M * √(gradSq h) * (2 * lapSq h)
      ≤ 2 * gradSq h * √(lapSq h) / √(nsq (eS c) : ℝ) := by
    have M0 : 0 ≤ M := by rw [hM]; positivity
    refine (pow_le_pow_iff_left₀ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (by linarith)) rhs0 two_ne_zero).1 ?_
    obtain ⟨a, ha⟩ : ∃ a, a = √(nsq (eS c) : ℝ) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = √(nsq (gS c) : ℝ) := ⟨_, rfl⟩
    have a0 : 0 < a := by rw [ha]; exact Real.sqrt_pos.2 E0
    have ab : a ≤ b := by rw [ha, hb]; exact Real.sqrt_le_sqrt EG
    have b0 : 0 < b := a0.trans_le ab
    rw [mul_pow, mul_pow, Real.sq_sqrt M0, Real.sq_sqrt g0, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt h0, ← ha, hM, ← ha, ← hb, μ2]
    have main : 4 * gradSq h ^ 2 * lapSq h * (1 / (3 * a * b))
        ≤ 4 * gradSq h ^ 2 * lapSq h * (1 / a ^ 2) := by
      refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos a0 2) ?_)
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h0)
      nlinarith
    refine le_trans (le_of_eq ?_) (main.trans (le_of_eq ?_))
    · have := gpos.ne'; have := hpos.ne'; have := a0.ne'; have := b0.ne'
      field_simp
      try ring
    · have := a0.ne'
      field_simp
      try ring
  refine Real.tsum_le_of_sum_le (fun p => X_nn h p) fun P => ?_
  obtain ⟨φ, hφ⟩ : ∃ φ : Mode × Mode → Mode × Mode, φ = fun p => (p.2, p.1 - p.2) := ⟨_, rfl⟩
  have inj : Function.Injective φ := by
    intro a b e
    rw [hφ] at e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    rw [e1] at e2
    exact Prod.ext (sub_left_inj.1 e2) e1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P.image φ := ⟨_, rfl⟩
  have s1 : ∑ p ∈ P, X h p = ∑ q ∈ Q, amp h (q.1 + q.2) * amp h q.1 * amp h q.2 := by
    rw [hQ, Finset.sum_image (fun x _ y _ e => inj e)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hφ]
    simp only [add_sub_cancel]
    rfl
  have s2 : ∑ q ∈ Q, amp h (q.1 + q.2) * amp h q.1 * amp h q.2
      ≤ ∑ q ∈ Q.image Prod.fst, ∑ r ∈ Q.image Prod.snd, amp h (q + r) * amp h q * amp h r := by
    rw [← Finset.sum_product' _ _ (fun q r => amp h (q + r) * amp h q * amp h r)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_)
      (fun q _ _ => mul_nonneg (mul_nonneg (amp_nn _ _) (amp_nn _ _)) (amp_nn _ _))
    exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
  rw [s1]
  refine s2.trans ?_
  exact (schur (amp h) w w0 M (2 * lapSq h) (gradSq h) Mle Wle (fin_grad G) _ _).trans num

lemma mixed (G : Good f) (c : Plane) (u : Mode) (u0 : u ≠ 0) (Λ : ℝ)
    (sL : Summable fun k => if onP c k ∧ cross u k = 0 then amp f k else 0)
    (hΛ : ∑' k, (if onP c k ∧ cross u k = 0 then amp f k else 0) ≤ Λ) :
    |stretching (proj c f) - stretching (res (fun k => onP c k ∧ cross u k ≠ 0) f)|
      ≤ 3 * Λ * gradSq (res (fun k => onP c k ∧ cross u k ≠ 0) f) := by
  obtain ⟨b, hb⟩ : ∃ b, b = res (fun k => onP c k ∧ cross u k ≠ 0) f := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Mode → ℝ, L = fun k => if onP c k ∧ cross u k = 0 then amp f k else 0 := ⟨_, rfl⟩
  have symO : ∀ k, (onP c (-k) ∧ cross u (-k) ≠ 0) ↔ (onP c k ∧ cross u k ≠ 0) := fun k => by
    rw [onP_neg, cross_neg, ne_eq, neg_eq_zero]
  have Gb : Good b := by rw [hb]; exact good_res G _ symO
  have Gp : Good (proj c f) := good_proj G c
  have L0 : ∀ k, 0 ≤ L k := fun k => by
    rw [hL]; dsimp only; split_ifs; exacts [amp_nn _ _, le_rfl]
  rw [← hL] at sL hΛ
  have O0 : ∀ k, 0 ≤ amp b k := amp_nn b
  have sL2 : Summable fun k => L k ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) (summ_sq G)
    refine pow_le_pow_left₀ (L0 k) ?_ 2
    rw [hL]; dsimp only; split_ifs; exacts [le_rfl, amp_nn _ _]
  have y1 := three (z := L) (a := amp b) (b := amp b) L0 O0 O0 sL (summ_sq Gb) (summ_sq Gb)
    (Equiv.refl _) (fun _ => Equiv.refl _) (fun r => Equiv.subLeft r)
    (fun p => L p.1 * amp b p.2 * amp b (p.1 - p.2)) (fun p => rfl)
  have y2 := three (z := L) (a := amp b) (b := amp b) L0 O0 O0 sL (summ_sq Gb) (summ_sq Gb)
    (Equiv.prodComm _ _) (fun _ => Equiv.refl _) (fun r => Equiv.subRight r)
    (fun p => L p.2 * amp b p.1 * amp b (p.1 - p.2)) (fun p => rfl)
  have y3 := three (z := L) (a := amp b) (b := amp b) L0 O0 O0 sL (summ_sq Gb) (summ_sq Gb)
    ⟨fun p => (p.1 - p.2, p.2), fun p => (p.1 + p.2, p.2), fun p => by simp, fun p => by simp⟩
    (fun r => Equiv.addLeft r) (fun _ => Equiv.refl _)
    (fun p => L (p.1 - p.2) * amp b p.1 * amp b p.2) (fun p => by
      show L (p.1 - p.2) * amp b p.1 * amp b p.2
        = L (p.1 - p.2) * amp b (p.1 - p.2 + p.2) * amp b p.2
      rw [sub_add_cancel])
  have half : (∑' k, amp b k ^ 2 + ∑' k, amp b k ^ 2) / 2 = gradSq b := by
    rw [tsum_sq]; ring
  rw [half] at y1 y2 y3
  have g0 : 0 ≤ gradSq b := by rw [← tsum_sq b]; exact tsum_nonneg fun _ => sq_nonneg _
  obtain ⟨Y, hY⟩ : ∃ Y : Mode × Mode → ℝ, Y = fun p => L p.1 * amp b p.2 * amp b (p.1 - p.2)
      + L p.2 * amp b p.1 * amp b (p.1 - p.2) + L (p.1 - p.2) * amp b p.1 * amp b p.2 := ⟨_, rfl⟩
  have sY : Summable Y := by rw [hY]; exact (y1.1.add y2.1).add y3.1
  have tY : ∑' p, Y p ≤ 3 * Λ * gradSq b := by
    rw [hY, (y1.1.add y2.1).tsum_add y3.1, y1.1.tsum_add y2.1]
    have m : (∑' k, L k) * gradSq b ≤ Λ * gradSq b := mul_le_mul_of_nonneg_right hΛ g0
    have := y1.2
    have := y2.2
    have := y3.2
    linarith
  have Y0 : ∀ p, 0 ≤ Y p := fun p => by
    rw [hY]
    exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (L0 _) (O0 _)) (O0 _))
      (mul_nonneg (mul_nonneg (L0 _) (O0 _)) (O0 _))) (mul_nonneg (mul_nonneg (L0 _) (O0 _)) (O0 _))
  have pt : ∀ p, ‖term (proj c f) p - term b p‖ ≤ Y p := by
    intro p
    rw [Real.norm_eq_abs, hb, show proj c f = res (onP c) f from rfl, term_res, term_res]
    by_cases all : onP c p.1 ∧ onP c p.2 ∧ onP c (p.1 - p.2)
    swap
    · rw [if_neg all, if_neg (fun q => all ⟨q.1.1, q.2.1.1, q.2.2.1⟩), sub_zero, abs_zero]
      exact Y0 p
    obtain ⟨h1, h2, h3⟩ := all
    rw [if_pos ⟨h1, h2, h3⟩]
    by_cases off : cross u p.1 ≠ 0 ∧ cross u p.2 ≠ 0 ∧ cross u (p.1 - p.2) ≠ 0
    · rw [if_pos ⟨⟨h1, off.1⟩, ⟨h2, off.2.1⟩, ⟨h3, off.2.2⟩⟩, sub_self, abs_zero]
      exact Y0 p
    rw [if_neg (fun q => off ⟨q.1.2, q.2.1.2, q.2.2.2⟩), sub_zero]
    have col : cross u p.1 = 0 → cross u p.2 = 0 → term f p = 0 := by
      intro a b'
      refine term_collinear f p (par_trans ?_ b' u0)
      rw [cross_swap, a, neg_zero]
    have le := term_le f p
    have Ln : ∀ k, onP c k → cross u k = 0 → L k = amp f k := fun k a b' => by
      rw [hL]; exact if_pos ⟨a, b'⟩
    have On : ∀ k, onP c k → cross u k ≠ 0 → amp b k = amp f k := fun k a b' => by
      rw [hb, amp_res, if_pos ⟨a, b'⟩]
    have d : cross u (p.1 - p.2) = cross u p.1 - cross u p.2 := cross_sub _ _ _
    have pos1 : 0 ≤ L p.1 * amp b p.2 * amp b (p.1 - p.2) := mul_nonneg (mul_nonneg (L0 _) (O0 _)) (O0 _)
    have pos2 : 0 ≤ L p.2 * amp b p.1 * amp b (p.1 - p.2) := mul_nonneg (mul_nonneg (L0 _) (O0 _)) (O0 _)
    have pos3 : 0 ≤ L (p.1 - p.2) * amp b p.1 * amp b p.2 := mul_nonneg (mul_nonneg (L0 _) (O0 _)) (O0 _)
    by_cases a1 : cross u p.1 = 0
    · by_cases a2 : cross u p.2 = 0
      · rw [col a1 a2, abs_zero]; exact Y0 p
      by_cases a3 : cross u (p.1 - p.2) = 0
      · rw [d, a1, zero_sub, neg_eq_zero] at a3
        exact absurd a3 a2
      have e : L p.1 * amp b p.2 * amp b (p.1 - p.2) = X f p := by
        rw [Ln _ h1 a1, On _ h2 a2, On _ h3 a3]; rfl
      rw [hY]; dsimp only; linarith
    by_cases a2 : cross u p.2 = 0
    · by_cases a3 : cross u (p.1 - p.2) = 0
      · rw [d, a2, sub_zero] at a3
        exact absurd a3 a1
      have e : L p.2 * amp b p.1 * amp b (p.1 - p.2) = X f p := by
        rw [Ln _ h2 a2, On _ h1 a1, On _ h3 a3]; unfold X; ring
      rw [hY]; dsimp only; linarith
    by_cases a3 : cross u (p.1 - p.2) = 0
    · have e : L (p.1 - p.2) * amp b p.1 * amp b p.2 = X f p := by
        rw [Ln _ h3 a3, On _ h1 a1, On _ h2 a2]; unfold X; ring
      rw [hY]; dsimp only; linarith
    exact absurd ⟨a1, a2, a3⟩ off
  rw [← hb, ← (stretch_hasSum Gp).tsum_eq, ← (stretch_hasSum Gb).tsum_eq,
    ← (summ_term Gp).tsum_sub (summ_term Gb), ← Real.norm_eq_abs]
  have sn : Summable fun p => ‖term (proj c f) p - term b p‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) pt sY
  exact (norm_tsum_le_tsum_norm sn).trans ((sn.tsum_le_tsum pt sY).trans tY)

lemma lap_res_le (G : Good f) (Q : Mode → Prop) [DecidablePred Q] (sym : ∀ k, Q (-k) ↔ Q k) :
    lapSq (res Q f) ≤ lapSq f := by
  have h := lap_res G Q sym
  have : 0 ≤ lapSq (res (fun k => ¬ Q k) f) := Jacobs.Geometry.Near.lapSq_nonneg' _
  linarith

lemma grad_nn (f : Field) : 0 ≤ gradSq f := Jacobs.Geometry.Near.gradSq_nonneg' f

theorem plane_bound (G : Good f) (c : Plane) :
    |stretching (proj c f)| ≤ 3 * gradSq (res (fun k => onP c k ∧ cross (eS c) k ≠ 0) f)
      * √(lapSq f) / √(nsq (eS c) : ℝ) := by
  have pi0 := Real.pi_pos
  have pi3 := Real.pi_gt_three
  have se := eS_spec c
  have E0 : (0:ℝ) < (nsq (eS c) : ℝ) := by exact_mod_cast nsq_pos se.2.1
  obtain ⟨a, ha⟩ : ∃ a, a = √(nsq (eS c) : ℝ) := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; exact Real.sqrt_pos.2 E0
  obtain ⟨L, hL⟩ : ∃ L : Mode → ℝ, L = fun k => if onP c k ∧ cross (eS c) k = 0 then amp f k else 0 := ⟨_, rfl⟩
  have L0 : ∀ k, 0 ≤ L k := fun k => by
    rw [hL]; dsimp only; split_ifs; exacts [amp_nn _ _, le_rfl]
  have Lfin : ∀ F : Finset Mode, ∑ k ∈ F, L k ≤ √(lapSq f) / (π * a) := by
    intro F
    obtain ⟨F', hF'⟩ : ∃ F', F' = F.filter (fun k => L k ≠ 0) := ⟨_, rfl⟩
    have mem : ∀ k ∈ F', (onP c k ∧ cross (eS c) k = 0) ∧ amp f k ≠ 0 := by
      intro k hk
      rw [hF', Finset.mem_filter] at hk
      have q := hk.2
      rw [hL] at q
      dsimp only at q
      split_ifs at q with h
      · exact ⟨h, q⟩
      · exact absurd rfl q
    have e0 : ∑ k ∈ F, L k = ∑ k ∈ F', L k := by
      rw [hF']; exact (Finset.sum_filter_ne_zero F).symm
    have rep2 : ∀ k : {k // k ∈ F'}, ∃ m : ℤ, ∀ i, k.1 i = m * eS c i := by
      intro k
      obtain ⟨⟨on, par⟩, _⟩ := mem k.1 k.2
      obtain ⟨m, n, h⟩ := basis c on
      have n0 : n = 0 := by
        have q : cross (eS c) k.1 = fun i => n * cross (eS c) (gS c) i := by
          have : k.1 = fun i => m * eS c i + n * gS c i := funext h
          rw [this]
          apply ext3 <;> simp only [cross0, cross1, cross2] <;> ring
        rw [par] at q
        by_contra bad
        apply (gS_spec c).2.1
        funext i
        have := congrFun q i
        simp only [Pi.zero_apply] at this
        exact (mul_eq_zero.1 this.symm).resolve_left bad
      exact ⟨m, fun i => by rw [h i, n0]; ring⟩
    choose φ hφ using rep2
    have inj : Function.Injective φ := by
      intro x y e
      apply Subtype.ext
      funext i
      rw [hφ x i, hφ y i, e]
    have wk : ∀ k : {k // k ∈ F'}, waveSq k.1 = 4 * π ^ 2 * (nsq (eS c) : ℝ) * (φ k : ℝ) ^ 2 := by
      intro k
      have e : k.1 = fun i => φ k * eS c i := funext (hφ k)
      have N : nsq k.1 = (φ k) ^ 2 * nsq (eS c) := by rw [← nsq_mul]; exact congrArg nsq e
      unfold waveSq
      rw [modeSq_nsq, N]; push_cast; ring
    have m0 : ∀ k : {k // k ∈ F'}, φ k ≠ 0 := by
      intro k z
      refine (mem k.1 k.2).2 ?_
      have : k.1 = 0 := by funext i; rw [hφ k i, z]; simp
      rw [this, amp_zero_wave]
    have wpos : ∀ k ∈ F', 0 < waveSq k := by
      intro k hk
      have q := wk ⟨k, hk⟩
      rw [q]
      have : (0:ℝ) < (φ ⟨k, hk⟩ : ℝ) ^ 2 := by
        have : (φ ⟨k, hk⟩ : ℝ) ≠ 0 := by exact_mod_cast m0 ⟨k, hk⟩
        positivity
      positivity
    have inv : ∑ k ∈ F', 1 / waveSq k ≤ 1 / (π ^ 2 * a ^ 2) := by
      have e : ∑ k ∈ F', 1 / waveSq k = (1 / (4 * π ^ 2 * (nsq (eS c) : ℝ)))
          * ∑ m ∈ F'.attach.image φ, (if m = 0 then 0 else 1 / (m:ℝ) ^ 2) := by
        rw [← Finset.sum_attach F' (fun k => 1 / waveSq k), Finset.sum_image (fun x _ y _ h => inj h),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [if_neg (m0 k), wk k, one_div_mul_one_div]
      have s := inv_sq_sum (F'.attach.image φ)
      have a2 : a ^ 2 = (nsq (eS c) : ℝ) := by rw [ha]; exact Real.sq_sqrt E0.le
      rw [e, a2]
      refine (mul_le_mul_of_nonneg_left s (by positivity)).trans (le_of_eq ?_)
      field_simp
    have CS := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul F' (r := fun k => L k)
      (f := fun k => waveSq k * L k ^ 2) (g := fun k => 1 / waveSq k)
      (fun k _ => mul_nonneg (waveSq_nn' _) (sq_nonneg _))
      (fun k _ => div_nonneg zero_le_one (waveSq_nn' _))
      (fun k hk => by
        have := (wpos k hk).ne'
        field_simp)
    have lap : ∑ k ∈ F', waveSq k * L k ^ 2 ≤ lapSq f := by
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) (fin_lap G F')
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (L0 k) ?_ 2) (waveSq_nn' _)
      rw [hL]; dsimp only; split_ifs; exacts [le_rfl, amp_nn _ _]
    have l0 : 0 ≤ lapSq f := Jacobs.Geometry.Near.lapSq_nonneg' f
    have sq : (∑ k ∈ F', L k) ^ 2 ≤ (√(lapSq f) / (π * a)) ^ 2 := by
      refine CS.trans ?_
      refine (mul_le_mul lap inv (Finset.sum_nonneg fun k _ => div_nonneg zero_le_one (waveSq_nn' _)) l0).trans
        (le_of_eq ?_)
      rw [div_pow, Real.sq_sqrt l0]; ring
    rw [e0]
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun k _ => L0 k)
      (div_nonneg (Real.sqrt_nonneg _) (by positivity)) two_ne_zero).1 sq
  have sL : Summable L := summable_of_sum_le L0 Lfin
  have tL : ∑' k, L k ≤ √(lapSq f) / (π * a) := Real.tsum_le_of_sum_le L0 Lfin
  rw [hL] at sL tL
  have m := mixed G c (eS c) se.2.1 _ sL tL
  obtain ⟨b, hb⟩ : ∃ b, b = res (fun k => onP c k ∧ cross (eS c) k ≠ 0) f := ⟨_, rfl⟩
  have symO : ∀ k, (onP c (-k) ∧ cross (eS c) (-k) ≠ 0) ↔ (onP c k ∧ cross (eS c) k ≠ 0) := fun k => by
    rw [onP_neg, cross_neg, ne_eq, neg_eq_zero]
  have Gb : Good b := by rw [hb]; exact good_res G _ symO
  have sup : ∀ k, amp b k ≠ 0 → onP c k ∧ cross (eS c) k ≠ 0 := by
    intro k hk
    rw [hb, amp_res] at hk
    split_ifs at hk with q
    · exact q
    · exact absurd rfl hk
  have P := (abs_stretch_le Gb).trans (pure Gb c sup)
  rw [← hb] at m ⊢
  rw [← ha] at P ⊢
  have lb : √(lapSq b) ≤ √(lapSq f) := Real.sqrt_le_sqrt (by rw [hb]; exact lap_res_le G _ symO)
  have g0 := grad_nn b
  have P' : |stretching b| ≤ 2 * gradSq b * √(lapSq f) / a :=
    P.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left lb (by linarith)) a0.le)
  have m' : |stretching (proj c f) - stretching b| ≤ gradSq b * √(lapSq f) / a := by
    refine m.trans ?_
    have e : 3 * (√(lapSq f) / (π * a)) * gradSq b = (3 / π) * (gradSq b * √(lapSq f) / a) := by
      have := a0.ne'; have := pi0.ne'; field_simp
    have t : 3 / π ≤ 1 := by rw [div_le_one pi0]; exact pi3.le
    rw [e]
    refine (mul_le_mul_of_nonneg_right t (div_nonneg (mul_nonneg g0 (Real.sqrt_nonneg _)) a0.le)).trans
      (le_of_eq (one_mul _))
  have tri := abs_sub_abs_le_abs_sub (stretching (proj c f)) (stretching b)
  have e : 2 * gradSq b * √(lapSq f) / a + gradSq b * √(lapSq f) / a = 3 * gradSq b * √(lapSq f) / a := by
    ring
  linarith

lemma disjoint_grad (G : Good f) (v : Mode) (v0 : v ≠ 0) (V : Finset Plane) (hV : ∀ c ∈ V, onP c v) :
    ∑ c ∈ V, gradSq (res (fun k => onP c k ∧ cross v k ≠ 0) f) ≤ gradSq f := by
  have symO : ∀ c : Plane, ∀ k, (onP c (-k) ∧ cross v (-k) ≠ 0) ↔ (onP c k ∧ cross v k ≠ 0) :=
    fun c k => by rw [onP_neg, cross_neg, ne_eq, neg_eq_zero]
  have s : ∀ c ∈ V, Summable fun k => amp (res (fun k => onP c k ∧ cross v k ≠ 0) f) k ^ 2 :=
    fun c _ => summ_sq (good_res G _ (symO c))
  simp only [← tsum_sq]
  rw [← Summable.tsum_finsetSum s]
  refine (summable_sum s).tsum_le_tsum (fun k => ?_) (summ_sq G)
  have one : (V.filter fun c => onP c k ∧ cross v k ≠ 0).card ≤ 1 := by
    refine Finset.card_le_one.2 fun c hc d hd => ?_
    rw [Finset.mem_filter] at hc hd
    have key : ∀ x ∈ V, onP x k → cross v k ≠ 0 → ∀ nz : cross v k ≠ 0, x = mk (cross v k) nz := by
      intro x hx on _ nz
      rw [eq_mk, bac]
      have a : dot (rep x) v = 0 := hV x hx
      have b : dot (rep x) k = 0 := on
      funext i; rw [a, b]; simp
    rw [key c hc.1 hc.2.1 hc.2.2 hc.2.2, key d hd.1 hd.2.1 hd.2.2 hc.2.2]
  have e : ∑ c ∈ V, amp (res (fun k => onP c k ∧ cross v k ≠ 0) f) k ^ 2
      = (V.filter fun c => onP c k ∧ cross v k ≠ 0).card * amp f k ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [amp_res]
    split_ifs <;> simp
  rw [e]
  have c1 : ((V.filter fun c => onP c k ∧ cross v k ≠ 0).card : ℝ) ≤ 1 := by exact_mod_cast one
  exact (mul_le_mul_of_nonneg_right c1 (sq_nonneg _)).trans (le_of_eq (one_mul _))

theorem through_vector (G : Good f) (v : Mode) (v0 : v ≠ 0) (V : Finset Plane) (hV : ∀ c ∈ V, onP c v) :
    ∑ c ∈ V, |stretching (proj c f)| ≤ 4 * gradSq f * √(lapSq f) := by
  have pi0 := Real.pi_pos
  have pi3 := Real.pi_gt_three
  have l0 : 0 ≤ lapSq f := Jacobs.Geometry.Near.lapSq_nonneg' f
  have one : ∀ c ∈ V, |stretching (proj c f)|
      ≤ 4 * √(lapSq f) * gradSq (res (fun k => onP c k ∧ cross v k ≠ 0) f) := by
    intro c hc
    have symO : ∀ k, (onP c (-k) ∧ cross v (-k) ≠ 0) ↔ (onP c k ∧ cross v k ≠ 0) := fun k => by
      rw [onP_neg, cross_neg, ne_eq, neg_eq_zero]
    obtain ⟨b, hb⟩ : ∃ b, b = res (fun k => onP c k ∧ cross v k ≠ 0) f := ⟨_, rfl⟩
    have Gb : Good b := by rw [hb]; exact good_res G _ symO
    obtain ⟨L, hL⟩ : ∃ L : Mode → ℝ, L = fun k => if onP c k ∧ cross v k = 0 then amp f k else 0 := ⟨_, rfl⟩
    have L0 : ∀ k, 0 ≤ L k := fun k => by
      rw [hL]; dsimp only; split_ifs; exacts [amp_nn _ _, le_rfl]
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.1 v0
    have Lfin : ∀ F : Finset Mode, ∑ k ∈ F, L k ≤ √(lapSq f) / π := by
      intro F
      obtain ⟨F', hF'⟩ : ∃ F', F' = F.filter (fun k => L k ≠ 0) := ⟨_, rfl⟩
      have mem : ∀ k ∈ F', (onP c k ∧ cross v k = 0) ∧ amp f k ≠ 0 := by
        intro k hk
        rw [hF', Finset.mem_filter] at hk
        have q := hk.2
        rw [hL] at q
        dsimp only at q
        split_ifs at q with h
        · exact ⟨h, q⟩
        · exact absurd rfl q
      have e0 : ∑ k ∈ F, L k = ∑ k ∈ F', L k := by
        rw [hF']; exact (Finset.sum_filter_ne_zero F).symm
      have rel : ∀ k ∈ F', ∀ i, v j * k i = k j * v i := by
        intro k hk i
        refine par_rel ?_ i j
        rw [cross_swap, (mem k hk).1.2, neg_zero]
      have kj : ∀ k ∈ F', k j ≠ 0 := by
        intro k hk z
        refine (mem k hk).2 ?_
        have : k = 0 := by
          funext i
          have := rel k hk i
          rw [z, zero_mul] at this
          exact (mul_eq_zero.1 this).resolve_left hj
        rw [this, amp_zero_wave]
      have inj : ∀ x ∈ F', ∀ y ∈ F', x j = y j → x = y := by
        intro x hx y hy e
        funext i
        have : v j * x i = v j * y i := by rw [rel x hx i, rel y hy i, e]
        exact mul_left_cancel₀ hj this
      have wk : ∀ k ∈ F', 4 * π ^ 2 * (k j : ℝ) ^ 2 ≤ waveSq k := by
        intro k _
        have : ((k j : ℤ) : ℝ) ^ 2 ≤ (nsq k : ℝ) := by
          have := sq_le_nsq k j
          rw [pow_two]; exact_mod_cast this
        unfold waveSq; rw [modeSq_nsq]
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have kj2 : ∀ k ∈ F', (0:ℝ) < (k j : ℝ) ^ 2 := by
        intro k hk
        have : (k j : ℝ) ≠ 0 := by exact_mod_cast kj k hk
        positivity
      have wpos : ∀ k ∈ F', 0 < waveSq k := fun k hk =>
        lt_of_lt_of_le (mul_pos (by positivity) (kj2 k hk)) (wk k hk)
      have inv : ∑ k ∈ F', 1 / waveSq k ≤ 1 / π ^ 2 := by
        have le : ∑ k ∈ F', 1 / waveSq k
            ≤ (1 / (4 * π ^ 2)) * ∑ m ∈ (F'.image (fun k : Mode => k j) : Finset ℤ), (if m = 0 then (0:ℝ) else 1 / (m:ℝ) ^ 2) := by
          rw [Finset.sum_image (fun x hx y hy h => inj x hx y hy h), Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk => ?_
          rw [if_neg (kj k hk), one_div_mul_one_div]
          exact one_div_le_one_div_of_le (mul_pos (by positivity) (kj2 k hk)) (wk k hk)
        have s := inv_sq_sum (F'.image (fun k : Mode => k j))
        refine le.trans ((mul_le_mul_of_nonneg_left s (by positivity)).trans (le_of_eq ?_))
        field_simp
      have CS := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul F' (r := fun k => L k)
        (f := fun k => waveSq k * L k ^ 2) (g := fun k => 1 / waveSq k)
        (fun k _ => mul_nonneg (waveSq_nn' _) (sq_nonneg _))
        (fun k _ => div_nonneg zero_le_one (waveSq_nn' _))
        (fun k hk => by
          have := (wpos k hk).ne'
          field_simp)
      have lap : ∑ k ∈ F', waveSq k * L k ^ 2 ≤ lapSq f := by
        refine le_trans (Finset.sum_le_sum fun k _ => ?_) (fin_lap G F')
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (L0 k) ?_ 2) (waveSq_nn' _)
        rw [hL]; dsimp only; split_ifs; exacts [le_rfl, amp_nn _ _]
      have sq' : (∑ k ∈ F', L k) ^ 2 ≤ (√(lapSq f) / π) ^ 2 := by
        refine CS.trans ?_
        refine (mul_le_mul lap inv (Finset.sum_nonneg fun k _ => div_nonneg zero_le_one (waveSq_nn' _)) l0).trans
          (le_of_eq ?_)
        rw [div_pow, Real.sq_sqrt l0]; ring
      rw [e0]
      exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun k _ => L0 k)
        (div_nonneg (Real.sqrt_nonneg _) pi0.le) two_ne_zero).1 sq'
    have sL : Summable L := summable_of_sum_le L0 Lfin
    have tL : ∑' k, L k ≤ √(lapSq f) / π := Real.tsum_le_of_sum_le L0 Lfin
    rw [hL] at sL tL
    have m := mixed G c v v0 _ sL tL
    rw [← hb] at m ⊢
    have g0 := grad_nn b
    have m' : |stretching (proj c f) - stretching b| ≤ gradSq b * √(lapSq f) := by
      refine m.trans ?_
      have e : 3 * (√(lapSq f) / π) * gradSq b = (3 / π) * (gradSq b * √(lapSq f)) := by
        have := pi0.ne'; field_simp
      have t : 3 / π ≤ 1 := by rw [div_le_one pi0]; exact pi3.le
      rw [e]
      exact (mul_le_mul_of_nonneg_right t (mul_nonneg g0 (Real.sqrt_nonneg _))).trans (le_of_eq (one_mul _))
    have offb : res (fun k => ¬ |dot (rep c) k| ≤ ((0:ℕ):ℤ)) b = res (fun _ => False) b := by
      funext k a
      rw [hb]
      unfold res
      by_cases q : onP c k
      · have z : dot (rep c) k = 0 := q
        simp [z]
      · simp [q]
    have onb : res (fun k => |dot (rep c) k| ≤ ((0:ℕ):ℤ)) b = b := by
      funext k a
      rw [hb]
      unfold res
      by_cases q : onP c k
      · have z : dot (rep c) k = 0 := q
        simp [z]
      · simp [q]
    have S0 : stretching (res (fun _ => False) b) = 0 := by
      have Gz : Good (res (fun _ => False) b) := good_res Gb _ (fun _ => Iff.rfl)
      rw [← (stretch_hasSum Gz).tsum_eq]
      have : term (res (fun _ => False) b) = fun _ => 0 := by
        funext p; rw [term_res]; simp
      rw [this, tsum_zero]
    have sl := slab_sq Gb (rep c) (rep_ne c) 0
    rw [offb, onb, S0, sub_zero] at sl
    have lb : lapSq b ≤ lapSq f := by rw [hb]; exact lap_res_le G _ symO
    have l0b : 0 ≤ lapSq b := Jacobs.Geometry.Near.lapSq_nonneg' b
    have P : |stretching b| ≤ 3 * gradSq b * √(lapSq f) := by
      refine (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
        two_ne_zero).1 ?_
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt l0]
      refine sl.trans ?_
      have e : (5:ℝ) * (2 * ((0:ℕ):ℝ) + 1) * gradSq b * gradSq b * lapSq b = 5 * (gradSq b ^ 2 * lapSq b) := by
        push_cast; ring
      rw [e]
      have u : gradSq b ^ 2 * lapSq b ≤ gradSq b ^ 2 * lapSq f := mul_le_mul_of_nonneg_left lb (sq_nonneg _)
      have v : 0 ≤ gradSq b ^ 2 * lapSq f := mul_nonneg (sq_nonneg _) l0
      nlinarith
    have tri := abs_sub_abs_le_abs_sub (stretching (proj c f)) (stretching b)
    have e : 3 * gradSq b * √(lapSq f) + gradSq b * √(lapSq f) = 4 * √(lapSq f) * gradSq b := by ring
    linarith
  refine (Finset.sum_le_sum one).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (disjoint_grad G v v0 V hV)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).trans (le_of_eq (by ring))

def box (N : ℕ) : Finset Mode := Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N:ℤ)) N

lemma mem_box {N : ℕ} {e : Mode} : e ∈ box N ↔ ∀ i, -(N:ℤ) ≤ e i ∧ e i ≤ N := by
  unfold box; simp [Fintype.mem_piFinset]

lemma card_box (N : ℕ) : (box N).card = (2 * N + 1) ^ 3 := by
  unfold box
  rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fin]
  have : ((N:ℤ) + 1 - -(N:ℤ)).toNat = 2 * N + 1 := by omega
  rw [this]

lemma box_sum (N : ℕ) : ∑ e ∈ box N, (if e = 0 then 0 else 1 / √(nsq e : ℝ)) ≤ 26 * (N:ℝ) ^ 2 := by
  induction N with
  | zero =>
    have : ∀ e ∈ box 0, (if e = 0 then (0:ℝ) else 1 / √(nsq e : ℝ)) = 0 := by
      intro e he
      rw [mem_box] at he
      have : e = 0 := by
        funext i
        have := he i
        simp only [CharP.cast_eq_zero, neg_zero] at this
        exact le_antisymm this.2 this.1
      rw [if_pos this]
    rw [Finset.sum_eq_zero this]; positivity
  | succ N ih =>
    have sub : box N ⊆ box (N+1) := by
      intro e he
      rw [mem_box] at he ⊢
      intro i
      have := he i
      push_cast; omega
    rw [← Finset.sum_sdiff sub]
    have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have one : ∀ e ∈ box (N+1) \ box N, (if e = 0 then (0:ℝ) else 1 / √(nsq e : ℝ)) ≤ 1 / ((N:ℝ) + 1) := by
      intro e he
      rw [Finset.mem_sdiff, mem_box, mem_box] at he
      obtain ⟨j, hj⟩ := not_forall.1 he.2
      have big : ((N:ℤ) + 1) * ((N:ℤ) + 1) ≤ nsq e := by
        refine le_trans ?_ (sq_le_nsq e j)
        have q : (N:ℤ) + 1 ≤ e j ∨ e j ≤ -((N:ℤ) + 1) := by omega
        have n0 : (0:ℤ) ≤ (N:ℤ) + 1 := by positivity
        rcases q with q | q
        · exact mul_le_mul q q n0 (n0.trans q)
        · have : (N:ℤ) + 1 ≤ -e j := by omega
          have := mul_le_mul this this n0 (n0.trans this)
          rwa [neg_mul_neg] at this
      have bigR : ((N:ℝ) + 1) ^ 2 ≤ (nsq e : ℝ) := by rw [pow_two]; exact_mod_cast big
      have e0 : e ≠ 0 := by
        intro z
        rw [z] at bigR
        have : nsq (0:Mode) = 0 := by unfold nsq; simp
        rw [this, Int.cast_zero] at bigR
        have : (0:ℝ) < ((N:ℝ) + 1) ^ 2 := by positivity
        linarith
      rw [if_neg e0]
      exact one_div_le_one_div_of_le (by positivity) (Real.le_sqrt_of_sq_le bigR)
    have cardR : ((box (N+1) \ box N).card : ℝ) = (2 * (N:ℝ) + 3) ^ 3 - (2 * (N:ℝ) + 1) ^ 3 := by
      rw [Finset.card_sdiff_of_subset sub, Nat.cast_sub (Finset.card_le_card sub), card_box, card_box]
      push_cast; ring
    have s := Finset.sum_le_sum one
    rw [Finset.sum_const, nsmul_eq_mul, cardR] at s
    have le : ((2 * (N:ℝ) + 3) ^ 3 - (2 * (N:ℝ) + 1) ^ 3) * (1 / ((N:ℝ) + 1)) ≤ 26 * (2 * (N:ℝ) + 1) := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    push_cast
    push_cast at ih
    nlinarith

theorem short_union (G : Good f) (N : ℕ) (V : Finset Plane) (hV : ∀ c ∈ V, ∀ i, |eS c i| ≤ (N:ℤ)) :
    ∑ c ∈ V, |stretching (proj c f)| ≤ 78 * (N:ℝ) ^ 2 * gradSq f * √(lapSq f) := by
  have g0 := grad_nn f
  have h0 : 0 ≤ √(lapSq f) := Real.sqrt_nonneg _
  have maps : ∀ c ∈ V, eS c ∈ V.image eS := fun c hc => Finset.mem_image_of_mem _ hc
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun c => |stretching (proj c f)|)]
  have fib : ∀ e ∈ V.image eS, ∑ c ∈ V.filter (fun c => eS c = e), |stretching (proj c f)|
      ≤ (3 * gradSq f * √(lapSq f)) * (if e = 0 then 0 else 1 / √(nsq e : ℝ)) := by
    intro e he
    obtain ⟨c0, _, hc0⟩ := Finset.mem_image.1 he
    have e0 : e ≠ 0 := by rw [← hc0]; exact (eS_spec c0).2.1
    have mem : ∀ c ∈ V.filter (fun c => eS c = e), eS c = e := fun c hc => (Finset.mem_filter.1 hc).2
    rw [if_neg e0]
    have one : ∀ c ∈ V.filter (fun c => eS c = e), |stretching (proj c f)|
        ≤ (3 * √(lapSq f) / √(nsq e : ℝ)) * gradSq (res (fun k => onP c k ∧ cross e k ≠ 0) f) := by
      intro c hc
      have := plane_bound G c
      rw [mem c hc] at this
      exact this.trans (le_of_eq (by ring))
    refine (Finset.sum_le_sum one).trans ?_
    rw [← Finset.mul_sum]
    have d := disjoint_grad G e e0 (V.filter fun c => eS c = e) (fun c hc => by
      rw [← mem c hc]; exact (eS_spec c).1)
    refine (mul_le_mul_of_nonneg_left d (div_nonneg (mul_nonneg (by norm_num) h0)
      (Real.sqrt_nonneg _))).trans (le_of_eq (by ring))
  refine (Finset.sum_le_sum fib).trans ?_
  rw [← Finset.mul_sum]
  have sub : V.image eS ⊆ box N := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 he
    rw [mem_box]
    exact fun i => abs_le.1 (hV c hc i)
  have s : ∑ e ∈ V.image eS, (if e = 0 then (0:ℝ) else 1 / √(nsq e : ℝ)) ≤ 26 * (N:ℝ) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub fun e _ _ => by
      split_ifs; exacts [le_rfl, by positivity]).trans (box_sum N)
  refine (mul_le_mul_of_nonneg_left s (mul_nonneg (mul_nonneg (by norm_num) g0) h0)).trans
    (le_of_eq (by ring))

lemma siegel {ν : Mode} (hν : ν ≠ 0) (L : ℕ) (hL : ∀ i, |ν i| ≤ (L:ℤ)) :
    ∃ k : Mode, k ≠ 0 ∧ dot ν k = 0 ∧ nsq k ≤ 9 * (L:ℤ) := by
  have L1 : 1 ≤ L := by
    obtain ⟨j, hj⟩ : ∃ j, ν j ≠ 0 := Function.ne_iff.1 hν
    have := hL j
    have := abs_pos.2 hj
    omega
  obtain ⟨M, hM⟩ : ∃ M, M = Nat.sqrt (3 * L) := ⟨_, rfl⟩
  have M2 : M * M ≤ 3 * L := by rw [hM]; exact Nat.sqrt_le _
  have M3 : 3 * L < (M+1) * (M+1) := by rw [hM]; exact Nat.lt_succ_sqrt _
  obtain ⟨D, hD⟩ : ∃ D : Finset Mode, D = Fintype.piFinset fun _ : Fin 3 => Finset.Icc (0:ℤ) M := ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ lo : ℤ, lo = M * (min (ν 0) 0 + min (ν 1) 0 + min (ν 2) 0) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : ℤ, hi = M * (max (ν 0) 0 + max (ν 1) 0 + max (ν 2) 0) := ⟨_, rfl⟩
  have mem : ∀ x ∈ D, dot ν x ∈ Finset.Icc lo hi := by
    intro x hx
    rw [hD, Fintype.mem_piFinset] at hx
    have t : ∀ i, (M:ℤ) * min (ν i) 0 ≤ x i * ν i ∧ x i * ν i ≤ (M:ℤ) * max (ν i) 0 := by
      intro i
      have h := Finset.mem_Icc.1 (hx i)
      rcases le_total (ν i) 0 with s | s
      · rw [min_eq_left s, max_eq_right s, mul_zero]
        exact ⟨mul_le_mul_of_nonpos_right h.2 s, mul_nonpos_of_nonneg_of_nonpos h.1 s⟩
      · rw [min_eq_right s, max_eq_left s, mul_zero]
        exact ⟨mul_nonneg h.1 s, mul_le_mul_of_nonneg_right h.2 s⟩
    rw [Finset.mem_Icc, hlo, hhi, dot3]
    have t0 := t 0
    have t1 := t 1
    have t2 := t 2
    constructor <;> linarith
  have width : hi - lo ≤ 3 * (M:ℤ) * L := by
    have e : ∀ i, max (ν i) 0 - min (ν i) 0 ≤ (L:ℤ) := by
      intro i
      have h := abs_le.1 (hL i)
      rcases le_total (ν i) 0 with s | s
      · rw [min_eq_left s, max_eq_right s]; omega
      · rw [min_eq_right s, max_eq_left s]; omega
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have : hi - lo = (M:ℤ) * ((max (ν 0) 0 - min (ν 0) 0) + (max (ν 1) 0 - min (ν 1) 0)
        + (max (ν 2) 0 - min (ν 2) 0)) := by rw [hlo, hhi]; ring
    rw [this, show 3 * (M:ℤ) * L = (M:ℤ) * (3 * L) by ring]
    exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have card : (Finset.Icc lo hi).card < D.card := by
    have cD : D.card = (M+1)^3 := by
      rw [hD, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Fintype.card_fin]
      have : ((M:ℤ) + 1 - 0).toNat = M + 1 := by omega
      rw [this]
    have big : 3 * M * L + 1 < (M+1)^3 := by
      have a : (3 * L + 1) * (M+1) ≤ (M+1) * (M+1) * (M+1) := Nat.mul_le_mul_right _ M3
      have b : 3 * M * L + 1 < (3 * L + 1) * (M+1) := by
        have : (3 * L + 1) * (M+1) = 3 * M * L + 3 * L + M + 1 := by ring
        omega
      have c : (M+1)^3 = (M+1) * (M+1) * (M+1) := by ring
      omega
    rw [cD, Int.card_Icc]
    have : (3:ℤ) * M * L = ((3 * M * L : ℕ) : ℤ) := by push_cast; ring
    rw [this] at width
    omega
  obtain ⟨x, hx, y, hy, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card mem
  refine ⟨x - y, sub_ne_zero.2 ne, by rw [dot_sub, eq, sub_self], ?_⟩
  have b : ∀ i, (x - y) i * (x - y) i ≤ (M:ℤ) * M := by
    intro i
    rw [hD, Fintype.mem_piFinset] at hx hy
    have a := Finset.mem_Icc.1 (hx i)
    have c := Finset.mem_Icc.1 (hy i)
    have q : |x i - y i| ≤ (M:ℤ) := abs_le.2 ⟨by omega, by omega⟩
    have := mul_le_mul q q (abs_nonneg _) (by positivity : (0:ℤ) ≤ M)
    rw [abs_mul_abs_self] at this
    simpa only [Pi.sub_apply] using this
  have M2' : (M:ℤ) * M ≤ 3 * L := by exact_mod_cast M2
  have b0 := b 0
  have b1 := b 1
  have b2 := b 2
  unfold nsq
  omega

lemma normal_short {ν : Mode} (hν : ν ≠ 0) (L : ℕ) (hL : ∀ i, |ν i| ≤ (L:ℤ)) (i : Fin 3) :
    |eS (mk ν hν) i| ≤ (Nat.sqrt (9 * L) : ℤ) := by
  obtain ⟨k, k0, kd, kn⟩ := siegel hν L hL
  have m := (eS_min (mk ν hν) ((onP_mk hν).2 kd) k0).trans kn
  have c := (sq_le_nsq (eS (mk ν hν)) i).trans m
  have : (eS (mk ν hν) i).natAbs ≤ Nat.sqrt (9 * L) := by
    refine Nat.le_sqrt.2 ?_
    have : ((eS (mk ν hν) i).natAbs : ℤ) * ((eS (mk ν hν) i).natAbs : ℤ) ≤ 9 * (L:ℤ) := by
      rw [Int.natAbs_mul_self']; exact c
    exact_mod_cast this
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

theorem normal_union (G : Good f) (L : ℕ) (V : Finset Plane)
    (hV : ∀ c ∈ V, ∃ ν : Mode, ∃ hν : ν ≠ 0, (∀ i, |ν i| ≤ (L:ℤ)) ∧ mk ν hν = c) :
    ∑ c ∈ V, |stretching (proj c f)| ≤ 702 * (L:ℝ) * gradSq f * √(lapSq f) := by
  have s := short_union G (Nat.sqrt (9 * L)) V (fun c hc i => by
    obtain ⟨ν, hν, hL, rfl⟩ := hV c hc
    exact normal_short hν L hL i)
  have q : ((Nat.sqrt (9 * L) : ℕ) : ℝ) ^ 2 ≤ 9 * (L:ℝ) := by
    have : Nat.sqrt (9 * L) ^ 2 ≤ 9 * L := Nat.sqrt_le' _
    exact_mod_cast this
  refine s.trans ?_
  have k : 0 ≤ gradSq f * √(lapSq f) := mul_nonneg (grad_nn f) (Real.sqrt_nonneg _)
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 78)) k
  calc 78 * ((Nat.sqrt (9 * L) : ℕ) : ℝ) ^ 2 * gradSq f * √(lapSq f)
      = 78 * ((Nat.sqrt (9 * L) : ℕ) : ℝ) ^ 2 * (gradSq f * √(lapSq f)) := by ring
    _ ≤ 78 * (9 * (L:ℝ)) * (gradSq f * √(lapSq f)) := this
    _ = 702 * (L:ℝ) * gradSq f * √(lapSq f) := by ring

theorem control (n : ℕ) (hn : 1 ≤ n) :
    ∃ c : Plane, onP c ![(n:ℤ), (n:ℤ)^2, (n:ℤ)^3] ∧ onP c ![0, 0, 1]
      ∧ ∀ ν : Mode, ∀ hν : ν ≠ 0, mk ν hν = c → ∃ i, (n:ℤ) ≤ |ν i| := by
  have n0 : (n:ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  obtain ⟨d, hd⟩ : ∃ d : Mode, d = ![(n:ℤ), -1, 0] := ⟨_, rfl⟩
  have d0 : d ≠ 0 := by
    intro z
    have := congrFun z 1
    rw [hd] at this
    simp at this
  refine ⟨mk d d0, (onP_mk d0).2 ?_, (onP_mk d0).2 ?_, fun ν hν e => ⟨0, ?_⟩⟩
  · rw [hd, dot3]; simp; ring
  · rw [hd, dot3]; simp
  have c := (mk_eq hν d0).1 e
  obtain ⟨_, _, h2⟩ := (cross_zero_iff _ _).1 c
  rw [hd] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  have v0 : ν 0 = -(n:ℤ) * ν 1 := by linear_combination -h2
  have v1 : ν 1 ≠ 0 := by
    intro z
    apply hν
    have z0 : ν 0 = 0 := by rw [v0, z, mul_zero]
    obtain ⟨h0, _, _⟩ := (cross_zero_iff _ _).1 c
    rw [hd] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0
    have z2 : ν 2 = 0 := by
      have : ν 2 * (-1) = 0 := by rw [← h0, mul_zero]
      omega
    exact ext3 (by simpa using z0) (by simpa using z) (by simpa using z2)
  rw [v0, abs_mul, abs_neg, Nat.abs_cast]
  have : 1 ≤ |ν 1| := abs_pos.2 v1
  exact le_mul_of_one_le_right (by positivity) this

end Jacobs.Geometry.Planes
