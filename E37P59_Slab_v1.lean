import E37P58_Split_v1

set_option linter.all false

open MeasureTheory Set Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Periodic Jacobs.Geometry.Lady Jacobs.Geometry.Agmon Jacobs.Geometry.Fluct
open Jacobs.Geometry.Duration (hs_mono)
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Slab

local notation "μ₁" => Jacobs.Geometry.Periodic.unit

def dot (d k : Mode) : ℤ := ∑ i, k i * d i

def res (P : Mode → Prop) [DecidablePred P] (f : Field) : Field := fun k a => if P k then f k a else 0

variable {f h : Field}

lemma dot_neg (d k : Mode) : dot d (-k) = -dot d k := by
  simp [dot, Finset.sum_neg_distrib]

lemma slab_sym (d : Mode) (K : ℕ) (k : Mode) : |dot d (-k)| ≤ (K:ℤ) ↔ |dot d k| ≤ (K:ℤ) := by
  rw [dot_neg, abs_neg]

lemma res_le (P : Mode → Prop) [DecidablePred P] (f : Field) (k : Mode) (a : Fin 3) :
    ‖res P f k a‖ ≤ ‖f k a‖ := by
  unfold res; split_ifs <;> simp

lemma good_res (G : Good f) (P : Mode → Prop) [DecidablePred P] (sym : ∀ k, P (-k) ↔ P k) :
    Good (res P f) := by
  refine ⟨(hs_mono (res_le P f) G.h4).1, fun k => ?_, fun k i => ?_, ?_⟩
  · by_cases h : P k
    · simpa [res, h] using G.d k
    · simp [res, h]
  · by_cases h : P k
    · simp only [res, sym, h, if_true]; exact G.r k i
    · simp [res, sym, h]
  · funext a; simp [res, G.z]

lemma res_add (P : Mode → Prop) [DecidablePred P] (f : Field) (k : Mode) (a : Fin 3) :
    f k a = res P f k a + res (fun k => ¬ P k) f k a := by
  by_cases h : P k <;> simp [res, h]

lemma modeE_res (P : Mode → Prop) [DecidablePred P] (f : Field) (k : Mode) :
    modeE f k = modeE (res P f) k + modeE (res (fun k => ¬ P k) f) k := by
  unfold modeE
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P k <;> simp [res, h]

lemma grad_res (G : Good f) (P : Mode → Prop) [DecidablePred P] (sym : ∀ k, P (-k) ↔ P k) :
    gradSq f = gradSq (res P f) + gradSq (res (fun k => ¬ P k) f) := by
  have sym' : ∀ k, ¬ P (-k) ↔ ¬ P k := fun k => not_congr (sym k)
  unfold gradSq
  rw [← (summable_grad (i2 (good_res G P sym))).tsum_add
    (summable_grad (i2 (good_res G (fun k => ¬ P k) sym')))]
  refine tsum_congr fun k => ?_
  rw [modeE_res P f k]; ring

lemma lap_res (G : Good f) (P : Mode → Prop) [DecidablePred P] (sym : ∀ k, P (-k) ↔ P k) :
    lapSq f = lapSq (res P f) + lapSq (res (fun k => ¬ P k) f) := by
  have sym' : ∀ k, ¬ P (-k) ↔ ¬ P k := fun k => not_congr (sym k)
  unfold lapSq
  rw [← (Jacobs.Geometry.Near.summable_lap (i2 (good_res G P sym))).tsum_add
    (Jacobs.Geometry.Near.summable_lap (i2 (good_res G (fun k => ¬ P k) sym')))]
  refine tsum_congr fun k => ?_
  rw [modeE_res P f k]; ring

def shift (d : Mode) (s : ℝ) (p : R3) : R3 :=
  (p.1 + s * (d 0 : ℝ), p.2.1 + s * (d 1 : ℝ), p.2.2 + s * (d 2 : ℝ))

lemma cont_shift (d : Mode) : Continuous fun q : ℝ × R3 => shift d q.1 q.2 := by
  unfold shift; fun_prop

lemma cont_shift_s (d : Mode) (p : R3) : Continuous fun s => shift d s p :=
  (cont_shift d).comp (continuous_id.prodMk continuous_const)

lemma cont_shift_p (d : Mode) (s : ℝ) : Continuous fun p => shift d s p :=
  (cont_shift d).comp (continuous_const.prodMk continuous_id)

lemma shift_zero (d : Mode) (p : R3) : shift d 0 p = p := by simp [shift]

lemma shift_shift (d : Mode) (s t : ℝ) (p : R3) : shift d s (shift d t p) = shift d (s + t) p := by
  unfold shift
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

lemma wv_shift (a m : ℤ) (x s : ℝ) : wv a (x + s * (m:ℝ)) = wv a x * wv (a * m) s := by
  unfold wv
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ec_shift (d n : Mode) (s : ℝ) (p : R3) : ec n (shift d s p) = ec n p * wv (dot d n) s := by
  have : dot d n = n 0 * d 0 + n 1 * d 1 + n 2 * d 2 := by simp [dot, Fin.sum_univ_three]
  rw [this, wv_add, wv_add]
  simp only [ec, shift, wv_shift]
  ring

lemma ser_shift_per (c : Mode → ℂ) (d : Mode) (s : ℝ) (p : R3) :
    ser c (shift d (s + 1) p) = ser c (shift d s p) := by
  unfold ser
  refine tsum_congr fun n => ?_
  rw [ec_shift, ec_shift, wv_per (dot d n) s]

lemma ser_per1 (c : Mode → ℂ) (x y z : ℝ) : ser c (x + 1, y, z) = ser c (x, y, z) := by
  unfold ser; exact tsum_congr fun n => by simp only [ec]; rw [wv_per (n 0) x]

lemma ser_per2 (c : Mode → ℂ) (x y z : ℝ) : ser c (x, y + 1, z) = ser c (x, y, z) := by
  unfold ser; exact tsum_congr fun n => by simp only [ec]; rw [wv_per (n 1) y]

lemma ser_per3 (c : Mode → ℂ) (x y z : ℝ) : ser c (x, y, z + 1) = ser c (x, y, z) := by
  unfold ser; exact tsum_congr fun n => by simp only [ec]; rw [wv_per (n 2) z]

lemma Ssq_per1 (h : Field) (y z : ℝ) : Function.Periodic (fun x => Ssq h (x, y, z)) 1 := fun x => by
  simp only [Ssq, Sm, U, ser_per1]

lemma Ssq_per2 (h : Field) (x z : ℝ) : Function.Periodic (fun y => Ssq h (x, y, z)) 1 := fun y => by
  simp only [Ssq, Sm, U, ser_per2]

lemma Ssq_per3 (h : Field) (x y : ℝ) : Function.Periodic (fun z => Ssq h (x, y, z)) 1 := fun z => by
  simp only [Ssq, Sm, U, ser_per3]

lemma Ssq_shift_per (h : Field) (d : Mode) (p : R3) :
    Function.Periodic (fun s => Ssq h (shift d s p)) 1 := fun s => by
  simp only [Ssq, Sm, U, ser_shift_per]

def dir (K : ℕ) (s : ℝ) : ℂ := ∑ m ∈ Finset.Icc (-(K:ℤ)) K, wv m s

def dirR (K : ℕ) (s : ℝ) : ℝ := (dir K s).re

lemma cont_dir (K : ℕ) : Continuous (dir K) := continuous_finsetSum _ fun m _ => cont_wv m

lemma star_dir (K : ℕ) (s : ℝ) : star (dir K s) = dir K s := by
  unfold dir
  rw [star_sum]
  refine Finset.sum_equiv (Equiv.neg ℤ) (fun m => ?_) (fun m _ => ?_)
  · simp only [Finset.mem_Icc, Equiv.neg_apply]; omega
  · simp only [star_wv, Equiv.neg_apply]

lemma dir_im (K : ℕ) (s : ℝ) : (dir K s).im = 0 := Complex.conj_eq_iff_im.1 (star_dir K s)

lemma int_unit_c (g : ℝ → ℂ) (c : Continuous g) : Integrable g μ₁ := c.integrableOn_Icc

lemma int_wv_dir (K : ℕ) (n : ℤ) : ∫ s, wv n s * dir K s ∂μ₁ = if |n| ≤ (K:ℤ) then 1 else 0 := by
  unfold dir
  simp only [Finset.mul_sum]
  have i : ∀ m ∈ Finset.Icc (-(K:ℤ)) K, Integrable (fun s => wv n s * wv m s) μ₁ := fun m _ =>
    int_unit_c _ ((cont_wv n).mul (cont_wv m))
  rw [integral_finsetSum _ i]
  have e : ∀ m : ℤ, ∫ s, wv n s * wv m s ∂μ₁ = if m = -n then 1 else 0 := by
    intro m
    simp only [← wv_add]
    rw [int_wv]
    exact if_congr (by omega) rfl rfl
  simp only [e]
  rw [Finset.sum_ite_eq' (Finset.Icc (-(K:ℤ)) K) (-n) (fun _ => (1:ℂ))]
  exact if_congr (by rw [Finset.mem_Icc, abs_le]; omega) rfl rfl

lemma int_dir_sq (K : ℕ) : ∫ s, dirR K s ^ 2 ∂μ₁ = 2 * K + 1 := by
  have h : ∫ s, dir K s * dir K s ∂μ₁ = (2 * (K:ℂ) + 1) := by
    have e : (fun s => dir K s * dir K s) = fun s => ∑ m ∈ Finset.Icc (-(K:ℤ)) K, wv m s * dir K s := by
      funext s
      rw [← Finset.sum_mul]; rfl
    have i : ∀ m ∈ Finset.Icc (-(K:ℤ)) K, Integrable (fun s => wv m s * dir K s) μ₁ := fun m _ =>
      int_unit_c _ ((cont_wv m).mul (cont_dir K))
    rw [e, integral_finsetSum _ i]
    have one : ∀ m ∈ Finset.Icc (-(K:ℤ)) K, ∫ s, wv m s * dir K s ∂μ₁ = 1 := by
      intro m hm
      rw [int_wv_dir, if_pos]
      rw [Finset.mem_Icc] at hm
      exact abs_le.2 hm
    rw [Finset.sum_congr rfl one, Finset.sum_const, Int.card_Icc]
    have : ((K:ℤ) + 1 - -(K:ℤ)).toNat = 2 * K + 1 := by omega
    rw [this]; push_cast; ring
  have re := integral_re (𝕜 := ℂ) (int_unit_c _ ((cont_dir K).mul (cont_dir K)))
  have e : (fun s => RCLike.re (dir K s * dir K s)) = fun s => dirR K s ^ 2 := by
    funext s
    simp [dirR, Complex.mul_re, dir_im, pow_two]
  simp only [Pi.mul_apply] at re
  rw [e, h] at re
  rw [re]
  simp

lemma cont_ser {c : Mode → ℂ} (hc : Summable fun n => ‖c n‖) : Continuous (ser c) := by
  unfold ser
  refine continuous_tsum (fun n => continuous_const.mul (cont_ec n)) hc fun n p => ?_
  rw [norm_mul, norm_ec, mul_one]

lemma repro {c : Mode → ℂ} (hc : Summable fun n => ‖c n‖) (d : Mode) (K : ℕ)
    (supp : ∀ n, ¬ |dot d n| ≤ (K:ℤ) → c n = 0) (p : R3) :
    ∫ s, ser c (shift d s p) * dir K s ∂μ₁ = ser c p := by
  have e : ∀ s, ser c (shift d s p) * dir K s = ∑' n, c n * ec n p * (wv (dot d n) s * dir K s) := by
    intro s
    unfold ser
    rw [← tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [ec_shift]; ring
  simp only [e]
  have int : ∀ n, Integrable (fun s => c n * ec n p * (wv (dot d n) s * dir K s)) μ₁ := fun n =>
    int_unit_c _ (continuous_const.mul ((cont_wv _).mul (cont_dir K)))
  have bound : ∀ s, ‖dir K s‖ ≤ 2 * (K:ℝ) + 1 := by
    intro s
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_wv, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
    have : ((K:ℤ) + 1 - -(K:ℤ)).toNat = 2 * K + 1 := by omega
    rw [this]; push_cast; exact le_rfl
  have sum : Summable fun n => ∫ s, ‖c n * ec n p * (wv (dot d n) s * dir K s)‖ ∂μ₁ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      (hc.mul_right (2 * (K:ℝ) + 1))
    refine (integral_mono (int n).norm (integrable_const (‖c n‖ * (2 * (K:ℝ) + 1))) fun s => ?_).trans_eq
      (by simp)
    simp only [norm_mul, norm_ec, norm_wv, mul_one, one_mul]
    exact mul_le_mul_of_nonneg_left (bound s) (norm_nonneg _)
  rw [← integral_tsum_of_summable_integral_norm int sum]
  unfold ser
  refine tsum_congr fun n => ?_
  rw [integral_const_mul, int_wv_dir]
  split_ifs with h
  · ring
  · rw [supp n h]; ring

lemma nik {c : Mode → ℂ} (hc : Summable fun n => ‖c n‖) (d : Mode) (K : ℕ)
    (supp : ∀ n, ¬ |dot d n| ≤ (K:ℤ) → c n = 0) (p : R3) :
    (ser c p).re ^ 2 ≤ (2 * K + 1) * ∫ s, (ser c (shift d s p)).re ^ 2 ∂μ₁ := by
  have cz : Continuous fun s => ser c (shift d s p) := (cont_ser hc).comp (cont_shift_s d p)
  have cg : Continuous fun s => (ser c (shift d s p)).re := Complex.continuous_re.comp cz
  have cD : Continuous (dirR K) := Complex.continuous_re.comp (cont_dir K)
  have e : (ser c p).re = ∫ s, (ser c (shift d s p)).re * dirR K s ∂μ₁ := by
    have re := integral_re (𝕜 := ℂ) (int_unit_c _ (cz.mul (cont_dir K)))
    simp only [Pi.mul_apply] at re
    have pt : (fun s => RCLike.re (ser c (shift d s p) * dir K s))
        = fun s => (ser c (shift d s p)).re * dirR K s := by
      funext s; simp [dirR, Complex.mul_re, dir_im]
    rw [pt, repro hc d K supp p] at re
    exact re.symm
  have C := cs (μ := μ₁) (fun s => (ser c (shift d s p)).re) (dirR K)
    (int_cont _ (cg.pow 2)) (int_cont _ (cD.pow 2)) (int_cont _ (cg.mul cD))
  rw [← e, int_dir_sq] at C
  rw [mul_comm]; exact C

lemma unit_shift {g : ℝ → ℝ} (per : Function.Periodic g 1) (a : ℝ) :
    ∫ s, g (s + a) ∂μ₁ = ∫ s, g s ∂μ₁ := by
  rw [int_unit_eq, int_unit_eq, intervalIntegral.integral_comp_add_right, zero_add, add_comm (1:ℝ) a]
  simpa using per.intervalIntegral_add_eq a 0

lemma unit_mul {g : ℝ → ℝ} (per : Function.Periodic g 1) (c : Continuous g) (n : ℤ) (hn : n ≠ 0) :
    ∫ s, g (s * (n:ℝ)) ∂μ₁ = ∫ s, g s ∂μ₁ := by
  have n0 : (n:ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  rw [int_unit_eq, int_unit_eq, intervalIntegral.integral_comp_mul_right _ n0]
  have h := per.intervalIntegral_add_zsmul_eq n 0 (fun a b => c.intervalIntegrable a b)
  simp only [zero_add, zsmul_eq_mul, mul_one] at h
  rw [zero_mul, one_mul, h, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ n0, one_mul]

lemma box_translate {F : R3 → ℝ} (c : Continuous F)
    (p1 : ∀ y z, Function.Periodic (fun x => F (x, y, z)) 1)
    (p2 : ∀ x z, Function.Periodic (fun y => F (x, y, z)) 1)
    (p3 : ∀ x y, Function.Periodic (fun z => F (x, y, z)) 1) (a b e : ℝ) :
    ∫ p, F (p.1 + a, p.2.1 + b, p.2.2 + e) ∂box = ∫ p, F p ∂box := by
  have c' : Continuous fun p : R3 => F (p.1 + a, p.2.1 + b, p.2.2 + e) := c.comp (by fun_prop)
  rw [box_iter _ c', box_iter F c]
  have z : ∀ x y, ∫ w, F (x, y, w + e) ∂μ₁ = ∫ w, F (x, y, w) ∂μ₁ := fun x y => unit_shift (p3 x y) e
  simp only [z]
  have y : ∀ x, ∫ v, ∫ w, F (x, v + b, w) ∂μ₁ ∂μ₁ = ∫ v, ∫ w, F (x, v, w) ∂μ₁ ∂μ₁ := fun x =>
    unit_shift (g := fun v => ∫ w, F (x, v, w) ∂μ₁)
      (fun v => integral_congr_ae (Eventually.of_forall fun w => p2 x w v)) b
  simp only [y]
  exact unit_shift (g := fun u => ∫ v, ∫ w, F (u, v, w) ∂μ₁ ∂μ₁)
    (fun u => integral_congr_ae (Eventually.of_forall fun v =>
      integral_congr_ae (Eventually.of_forall fun w => p1 v w u))) a

lemma box_last {H : R3 → ℝ} (c : Continuous H) :
    ∫ p, H p ∂box = ∫ z, ∫ x, ∫ y, H (x, y, z) ∂μ₁ ∂μ₁ ∂μ₁ := by
  rw [box_iter H c]
  have s1 : ∀ x, ∫ y, ∫ z, H (x, y, z) ∂μ₁ ∂μ₁ = ∫ z, ∫ y, H (x, y, z) ∂μ₁ ∂μ₁ := fun x =>
    swap2 (fun y z => H (x, y, z)) (c.comp (continuous_const.prodMk continuous_id))
  simp only [s1]
  exact swap2 (fun x z => ∫ y, H (x, y, z) ∂μ₁)
    (cont_int (fun (q : ℝ × ℝ) y => H (q.1, y, q.2)) (c.comp (by fun_prop)))

lemma shift_ev (j : Fin 3) (d : Mode) (a b c : ℝ) :
    shift d c (ev j (a, b, 0))
      = ev j (a + c * (d (d1 j) : ℝ), b + c * (d (d2 j) : ℝ), c * (d j : ℝ)) := by
  fin_cases j <;> simp [shift, ev, d1, d2]

lemma ev_per {F : R3 → ℝ} (p1 : ∀ y z, Function.Periodic (fun x => F (x, y, z)) 1)
    (p2 : ∀ x z, Function.Periodic (fun y => F (x, y, z)) 1)
    (p3 : ∀ x y, Function.Periodic (fun z => F (x, y, z)) 1) (j : Fin 3) :
    (∀ y z, Function.Periodic (fun x => F (ev j (x, y, z))) 1)
    ∧ (∀ x z, Function.Periodic (fun y => F (ev j (x, y, z))) 1)
    ∧ (∀ x y, Function.Periodic (fun z => F (ev j (x, y, z))) 1) := by
  fin_cases j
  · exact ⟨fun y z x => p2 z y x, fun x z y => p3 z x y, fun x y z => p1 x y z⟩
  · exact ⟨fun y z x => p1 z y x, fun x z y => p3 x z y, fun x y z => p2 x y z⟩
  · exact ⟨fun y z x => p1 y z x, fun x z y => p2 x z y, fun x y z => p3 x y z⟩

lemma box_cover (j : Fin 3) (d : Mode) (hj : d j ≠ 0) {F : R3 → ℝ} (c : Continuous F)
    (p1 : ∀ y z, Function.Periodic (fun x => F (x, y, z)) 1)
    (p2 : ∀ x z, Function.Periodic (fun y => F (x, y, z)) 1)
    (p3 : ∀ x y, Function.Periodic (fun z => F (x, y, z)) 1) :
    ∫ p, F (shift d p.2.2 (ev j (p.1, p.2.1, 0))) ∂box = ∫ p, F p ∂box := by
  obtain ⟨q1, q2, q3⟩ := ev_per p1 p2 p3 j
  obtain ⟨F', hF'⟩ : ∃ F' : R3 → ℝ, F' = fun p => F (ev j p) := ⟨_, rfl⟩
  have cF' : Continuous F' := by rw [hF']; exact c.comp (cont_ev j)
  have r1 : ∀ y z, Function.Periodic (fun x => F' (x, y, z)) 1 := by rw [hF']; exact q1
  have r2 : ∀ x z, Function.Periodic (fun y => F' (x, y, z)) 1 := by rw [hF']; exact q2
  have r3 : ∀ x y, Function.Periodic (fun z => F' (x, y, z)) 1 := by rw [hF']; exact q3
  have e : (fun p : R3 => F (shift d p.2.2 (ev j (p.1, p.2.1, 0))))
      = fun p => F' (p.1 + p.2.2 * (d (d1 j) : ℝ), p.2.1 + p.2.2 * (d (d2 j) : ℝ), p.2.2 * (d j : ℝ)) := by
    funext p; rw [hF', shift_ev]
  have cc : Continuous fun p : R3 =>
      F' (p.1 + p.2.2 * (d (d1 j) : ℝ), p.2.1 + p.2.2 * (d (d2 j) : ℝ), p.2.2 * (d j : ℝ)) :=
    cF'.comp (by fun_prop)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun z => ∫ x, ∫ y, F' (x, y, z) ∂μ₁ ∂μ₁ := ⟨_, rfl⟩
  have cφ : Continuous φ := by
    rw [hφ]
    have inner : Continuous fun q : ℝ × ℝ => ∫ y, F' (q.2, y, q.1) ∂μ₁ :=
      cont_int (fun (q : ℝ × ℝ) y => F' (q.2, y, q.1)) (cF'.comp (by fun_prop))
    exact cont_int (fun (z : ℝ) x => ∫ y, F' (x, y, z) ∂μ₁) inner
  have perφ : Function.Periodic φ 1 := fun z => by
    rw [hφ]
    exact integral_congr_ae (Eventually.of_forall fun x =>
      integral_congr_ae (Eventually.of_forall fun y => r3 x y z))
  have tr : ∀ a b z : ℝ, ∫ x, ∫ y, F' (x + a, y + b, z) ∂μ₁ ∂μ₁ = φ z := by
    intro a b z
    have iy : ∀ x, ∫ y, F' (x + a, y + b, z) ∂μ₁ = ∫ y, F' (x + a, y, z) ∂μ₁ := fun x =>
      unit_shift (r2 (x + a) z) b
    simp only [iy]
    rw [hφ]
    exact unit_shift (g := fun x => ∫ y, F' (x, y, z) ∂μ₁)
      (fun x => integral_congr_ae (Eventually.of_forall fun y => r1 y z x)) a
  have R : ∫ p, F p ∂box = ∫ z, φ z ∂μ₁ := by
    rw [← inv_ev j F c, ← hF', box_last cF', hφ]
  rw [e, box_last cc, R]
  have step : ∀ z : ℝ, ∫ x, ∫ y, F' (x + z * (d (d1 j) : ℝ), y + z * (d (d2 j) : ℝ), z * (d j : ℝ)) ∂μ₁ ∂μ₁
      = φ (z * (d j : ℝ)) := fun z => tr _ _ _
  simp only [step]
  exact unit_mul perφ cφ (d j) hj

lemma key_dir (j : Fin 3) (d : Mode) (hj : d j ≠ 0) (G : Good h) (w : R3 → ℝ) (cw : Continuous w)
    (w1 : ∀ y z, Function.Periodic (fun x => w (x, y, z)) 1)
    (w2 : ∀ x z, Function.Periodic (fun y => w (x, y, z)) 1)
    (w3 : ∀ x y, Function.Periodic (fun z => w (x, y, z)) 1)
    (inv : ∀ c p, w (shift d c p) = w p) :
    (∫ p, w p * Ssq h p ∂box) ^ 2 ≤ (∫ p, w p ^ 2 ∂box) * (5 / 8 * gradSq h * lapSq h) := by
  obtain ⟨A, hA⟩ : ∃ A : R3 → R3, A = fun p => shift d p.2.2 (ev j (p.1, p.2.1, 0)) := ⟨_, rfl⟩
  have cA : Continuous A := by
    rw [hA]
    exact (cont_shift d).comp ((continuous_snd.comp continuous_snd).prodMk
      ((cont_ev j).comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_const))))
  have eA : ∀ a b c : ℝ, A (a, b, c)
      = ev j (a + c * (d (d1 j) : ℝ), b + c * (d (d2 j) : ℝ), c * (d j : ℝ)) := fun a b c => by
    rw [hA]; exact shift_ev j d a b c
  set g : Fin 3 × Fin 3 → R3 → ℝ := fun q p => Sm h q.1 q.2 (A p) with hg
  set g1 : Fin 3 × Fin 3 → R3 → ℝ := fun q p => Sm (dF (d1 j) h) q.1 q.2 (A p) with hg1
  set g2 : Fin 3 × Fin 3 → R3 → ℝ := fun q p => Sm (dF (d2 j) h) q.1 q.2 (A p) with hg2
  have F : Fam g g1 g2 := by
    refine ⟨fun q => (cont_Sm G.h4 _ _).comp cA, fun q => (cont_Sm_dF G.h4 _ _ _).comp cA,
      fun q => (cont_Sm_dF G.h4 _ _ _).comp cA, fun q a b c => ?_, fun q a b c => ?_,
      fun q b c => fun t => ?_, fun q a c => fun t => ?_⟩
    · have D := (deriv_a j G q.1 q.2 (a + c * (d (d1 j) : ℝ)) (b + c * (d (d2 j) : ℝ))
        (c * (d j : ℝ))).comp_add_const a (c * (d (d1 j) : ℝ))
      simp only [hg, hg1, eA]; exact D
    · have D := (deriv_b j G q.1 q.2 (a + c * (d (d1 j) : ℝ)) (b + c * (d (d2 j) : ℝ))
        (c * (d j : ℝ))).comp_add_const b (c * (d (d2 j) : ℝ))
      simp only [hg, hg2, eA]; exact D
    · have P := per_a j G q.1 q.2 (b + c * (d (d2 j) : ℝ)) (c * (d j : ℝ)) (t + c * (d (d1 j) : ℝ))
      simp only [hg, eA]
      rw [add_right_comm]; exact P
    · have P := per_b j G q.1 q.2 (a + c * (d (d1 j) : ℝ)) (c * (d j : ℝ)) (t + c * (d (d2 j) : ℝ))
      simp only [hg, eA]
      rw [add_right_comm t]; exact P
  have cov : ∀ F : R3 → ℝ, Continuous F → (∀ y z, Function.Periodic (fun x => F (x, y, z)) 1)
      → (∀ x z, Function.Periodic (fun y => F (x, y, z)) 1)
      → (∀ x y, Function.Periodic (fun z => F (x, y, z)) 1) → ∫ p, F (A p) ∂box = ∫ p, F p ∂box := by
    intro F c p1 p2 p3
    rw [hA]; exact box_cover j d hj c p1 p2 p3
  have cd : ∀ v : Fin 3, Continuous (Ssq (dF v h)) := fun v =>
    continuous_finsetSum _ fun q _ => (cont_Sm_dF G.h4 v q.1 q.2).pow 2
  have A0 : ∫ p, sq g p ∂box = gradSq h / 2 := by
    rw [show (∫ p, sq g p ∂box) = ∫ p, Ssq h (A p) ∂box from rfl,
      cov _ (cont_Ssq G) (Ssq_per1 h) (Ssq_per2 h) (Ssq_per3 h), int_Ssq G]
  have B1 : ∫ p, sq g1 p ∂box = ∫ p, Ssq (dF (d1 j) h) p ∂box :=
    cov _ (cd _) (Ssq_per1 _) (Ssq_per2 _) (Ssq_per3 _)
  have B2 : ∫ p, sq g2 p ∂box = ∫ p, Ssq (dF (d2 j) h) p ∂box :=
    cov _ (cd _) (Ssq_per1 _) (Ssq_per2 _) (Ssq_per3 _)
  have ne : d1 j ≠ d2 j := by fin_cases j <;> decide
  have P : 4 * π ^ 2 * ∫ p, sq g p ∂box ≤ lapSq h / 2 := by
    rw [A0]; have := grad_le_lap (i2 G); nlinarith
  have S : (∫ p, sq g1 p ∂box) + ∫ p, sq g2 p ∂box ≤ lapSq h / 2 := by
    rw [B1, B2]; exact int_Ssq_dF G _ _ ne
  have L := lady F (lapSq h / 2) P S
  rw [A0] at L
  have cP := cont_Phi (g := g) F.c
  set w0 : ℝ × ℝ → ℝ := fun q => w (ev j (q.1, q.2, 0)) with hw0
  have cw0 : Continuous w0 := cw.comp ((cont_ev j).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have cW : Continuous fun p => w (A p) := cw.comp cA
  have cprod : Continuous fun p => w p * Ssq h p := cw.mul (cont_Ssq G)
  have ind : ∀ a b c : ℝ, w (A (a, b, c)) = w0 (a, b) := fun a b c => by
    rw [hA]; exact inv c _
  have e1 : ∫ p, w p * Ssq h p ∂box = ∫ q, w0 q * Phi g q.1 q.2 ∂((Measure.prod μ₁ μ₁)) := by
    have i : Integrable (fun q : ℝ × ℝ => w0 q * Phi g q.1 q.2) ((Measure.prod μ₁ μ₁)) := int2 _ (cw0.mul cP)
    rw [← cov _ cprod (fun y z x => congrArg₂ (· * ·) (w1 y z x) (Ssq_per1 h y z x))
        (fun x z y => congrArg₂ (· * ·) (w2 x z y) (Ssq_per2 h x z y))
        (fun x y z => congrArg₂ (· * ·) (w3 x y z) (Ssq_per3 h x y z)),
      box_iter (fun p => w (A p) * Ssq h (A p)) (cprod.comp cA), integral_prod _ i]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    show ∫ c, w (A (a, b, c)) * Ssq h (A (a, b, c)) ∂μ₁ = w0 (a, b) * Phi g a b
    unfold Phi
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    show w (A (a, b, c)) * Ssq h (A (a, b, c)) = w0 (a, b) * sq g (a, b, c)
    rw [ind a b c]; rfl
  have e2 : ∫ q, w0 q ^ 2 ∂((Measure.prod μ₁ μ₁)) = ∫ p, w p ^ 2 ∂box := by
    have i : Integrable (fun q : ℝ × ℝ => w0 q ^ 2) ((Measure.prod μ₁ μ₁)) := int2 _ (cw0.pow 2)
    have c2 : Continuous fun p => w p ^ 2 := cw.pow 2
    rw [← cov _ c2 (fun y z x => congrArg (· ^ 2) (w1 y z x)) (fun x z y => congrArg (· ^ 2) (w2 x z y))
        (fun x y z => congrArg (· ^ 2) (w3 x y z)),
      box_iter (fun p => w (A p) ^ 2) (c2.comp cA), integral_prod _ i]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    show w0 (a, b) ^ 2 = ∫ c, w (A (a, b, c)) ^ 2 ∂μ₁
    have : (fun c => w (A (a, b, c)) ^ 2) = fun _ => w0 (a, b) ^ 2 := funext fun c => by rw [ind a b c]
    rw [this, integral_const]; simp [Jacobs.Geometry.Periodic.unit]
  have e3 : ∫ q, Phi g q.1 q.2 ^ 2 ∂((Measure.prod μ₁ μ₁)) = ∫ x, ∫ y, Phi g x y ^ 2 ∂μ₁ ∂μ₁ :=
    integral_prod _ (int2 (fun q => Phi g q.1 q.2 ^ 2) (cP.pow 2))
  have C := cs (μ := (Measure.prod μ₁ μ₁)) w0 (fun q => Phi g q.1 q.2)
    (int2 _ (cw0.pow 2)) (int2 _ (cP.pow 2)) (int2 _ (cw0.mul cP))
  rw [← e1, e2, e3] at C
  refine C.trans (mul_le_mul_of_nonneg_left (L.trans (le_of_eq (by ring))) (integral_nonneg fun p => sq_nonneg _))

def Wt (d : Mode) (K : ℕ) (h : Field) (p : R3) : ℝ :=
  Real.sqrt ((2 * K + 1) * ∫ s, Ssq h (shift d s p) ∂μ₁)

lemma int_box_unit (H : R3 × ℝ → ℝ) (c : Continuous H) : Integrable H (box.prod μ₁) := by
  have : box.prod μ₁ = ((volume.prod (volume.prod volume)).prod volume).restrict
      ((Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) ×ˢ Icc (0:ℝ) 1) := by
    unfold box Jacobs.Geometry.Periodic.unit
    rw [Measure.prod_restrict, Measure.prod_restrict, Measure.prod_restrict]
  rw [this]
  exact c.continuousOn.integrableOn_compact
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc)

lemma cont_Wt (d : Mode) (K : ℕ) (G : Good h) : Continuous (Wt d K h) := by
  unfold Wt
  refine (continuous_const.mul (cont_int (fun (p : R3) s => Ssq h (shift d s p)) ?_)).sqrt
  exact (cont_Ssq G).comp ((cont_shift d).comp (continuous_snd.prodMk continuous_fst))

lemma int_Wt_sq (d : Mode) (K : ℕ) (G : Good h) :
    ∫ p, Wt d K h p ^ 2 ∂box = (2 * K + 1) * (gradSq h / 2) := by
  have e : (fun p => Wt d K h p ^ 2) = fun p => (2 * (K:ℝ) + 1) * ∫ s, Ssq h (shift d s p) ∂μ₁ := by
    funext p
    unfold Wt
    exact Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg fun s => Ssq_nn _ _))
  rw [e, integral_const_mul]
  have c : Continuous fun q : R3 × ℝ => Ssq h (shift d q.2 q.1) :=
    (cont_Ssq G).comp ((cont_shift d).comp (continuous_snd.prodMk continuous_fst))
  have i : Integrable (Function.uncurry fun (p : R3) (s : ℝ) => Ssq h (shift d s p)) (box.prod μ₁) :=
    int_box_unit _ c
  rw [integral_integral_swap i]
  have tr : ∀ s, ∫ p, Ssq h (shift d s p) ∂box = gradSq h / 2 := fun s => by
    rw [← int_Ssq G]
    exact box_translate (cont_Ssq G) (Ssq_per1 h) (Ssq_per2 h) (Ssq_per3 h) _ _ _
  simp only [tr, integral_const, probReal_univ, one_smul]

lemma Wt_shift (d : Mode) (K : ℕ) (h : Field) (t : ℝ) (p : R3) : Wt d K h (shift d t p) = Wt d K h p := by
  unfold Wt
  simp only [shift_shift]
  rw [unit_shift (Ssq_shift_per h d p) t]

lemma Wt_per1 (d : Mode) (K : ℕ) (h : Field) (y z : ℝ) : Function.Periodic (fun x => Wt d K h (x, y, z)) 1 := by
  intro x
  have e : ∀ s, Ssq h (shift d s (x + 1, y, z)) = Ssq h (shift d s (x, y, z)) := fun s => by
    unfold shift
    simp only
    rw [add_right_comm x]
    exact Ssq_per1 h _ _ _
  simp only [Wt, e]

lemma Wt_per2 (d : Mode) (K : ℕ) (h : Field) (x z : ℝ) : Function.Periodic (fun y => Wt d K h (x, y, z)) 1 := by
  intro y
  have e : ∀ s, Ssq h (shift d s (x, y + 1, z)) = Ssq h (shift d s (x, y, z)) := fun s => by
    unfold shift
    simp only
    rw [add_right_comm y]
    exact Ssq_per2 h _ _ _
  simp only [Wt, e]

lemma Wt_per3 (d : Mode) (K : ℕ) (h : Field) (x y : ℝ) : Function.Periodic (fun z => Wt d K h (x, y, z)) 1 := by
  intro z
  have e : ∀ s, Ssq h (shift d s (x, y, z + 1)) = Ssq h (shift d s (x, y, z)) := fun s => by
    unfold shift
    simp only
    rw [add_right_comm z]
    exact Ssq_per3 h _ _ _
  simp only [Wt, e]

lemma sco_res (d : Mode) (K : ℕ) (f : Field) (i l : Fin 3) (n : Mode) (hn : ¬ |dot d n| ≤ (K:ℤ)) :
    sco (res (fun k => |dot d k| ≤ (K:ℤ)) f) i l n = 0 := by
  simp [sco, dF, res, hn]

lemma sqrt_Ssq_le (d : Mode) (K : ℕ) (G : Good f) (p : R3) :
    Real.sqrt (Ssq (res (fun k => |dot d k| ≤ (K:ℤ)) f) p)
      ≤ Wt d K (res (fun k => |dot d k| ≤ (K:ℤ)) f) p := by
  obtain ⟨a, ha⟩ : ∃ a, a = res (fun k => |dot d k| ≤ (K:ℤ)) f := ⟨_, rfl⟩
  have Ga : Good a := by rw [ha]; exact good_res G _ (slab_sym d K)
  have one : ∀ q : Fin 3 × Fin 3, Sm a q.1 q.2 p ^ 2
      ≤ (2 * K + 1) * ∫ s, Sm a q.1 q.2 (shift d s p) ^ 2 ∂μ₁ := by
    intro q
    have N := nik (summ_sco (i3 Ga) q.1 q.2) d K (fun n hn => by rw [ha]; exact sco_res d K f _ _ n hn) p
    simp only [← Sm_eq (i3 Ga)] at N
    exact N
  have ci : ∀ q : Fin 3 × Fin 3, Integrable (fun s => Sm a q.1 q.2 (shift d s p) ^ 2) μ₁ := fun q =>
    int_cont _ (((cont_Sm Ga.h4 q.1 q.2).comp (cont_shift_s d p)).pow 2)
  have tot : Ssq a p ≤ (2 * K + 1) * ∫ s, Ssq a (shift d s p) ∂μ₁ := by
    have e : ∫ s, Ssq a (shift d s p) ∂μ₁ = ∑ q : Fin 3 × Fin 3, ∫ s, Sm a q.1 q.2 (shift d s p) ^ 2 ∂μ₁ := by
      unfold Ssq
      exact integral_finsetSum _ fun q _ => ci q
    rw [e, Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => one q
  rw [← ha]
  unfold Wt
  exact Real.sqrt_le_sqrt tot

lemma det_diff (M N : Matrix (Fin 3) (Fin 3) ℝ) (sM : ∀ i l, M i l = M l i) (sN : ∀ i l, N i l = N l i)
    (tM : M 0 0 + M 1 1 + M 2 2 = 0) (tN : N 0 0 + N 1 1 + N 2 2 = 0) :
    |(M + N).det - N.det| ≤ Real.sqrt (∑ q : Fin 3 × Fin 3, M q.1 q.2 ^ 2)
      * ((∑ q : Fin 3 × Fin 3, N q.1 q.2 ^ 2) + ∑ q : Fin 3 × Fin 3, (M + N) q.1 q.2 ^ 2) / 2 := by
  obtain ⟨F, hF⟩ : ∃ F, F = M + N := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin 3) (Fin 3) ℝ, C = Matrix.of fun i l => (N i l + F i l) / 2 := ⟨_, rfl⟩
  have sF : ∀ i l, F i l = F l i := fun i l => by rw [hF, Matrix.add_apply, Matrix.add_apply, sM, sN]
  have tF : F 0 0 + F 1 1 + F 2 2 = 0 := by
    rw [hF]; simp only [Matrix.add_apply]; linarith
  have id : F.det - N.det = (1/6) * (T3 M N N + 4 * T3 M C C + T3 M F F) := by
    rw [det_cube F sF tF, det_cube N sN tN]
    subst hC hF
    simp only [T3, Fin.sum_univ_three, Matrix.add_apply, Matrix.of_apply]
    ring
  have hC2 : ∑ q : Fin 3 × Fin 3, C q.1 q.2 ^ 2
      ≤ ((∑ q : Fin 3 × Fin 3, N q.1 q.2 ^ 2) + ∑ q : Fin 3 × Fin 3, F q.1 q.2 ^ 2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [hC, Matrix.of_apply]
    nlinarith [sq_nonneg (N q.1 q.2 - F q.1 q.2)]
  have a := T3_le M N
  have b := T3_le M C
  have c := T3_le M F
  have m0 := Real.sqrt_nonneg (∑ q : Fin 3 × Fin 3, M q.1 q.2 ^ 2)
  rw [← hF, id, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/6)]
  have tri : |T3 M N N + 4 * T3 M C C + T3 M F F| ≤ |T3 M N N| + 4 * |T3 M C C| + |T3 M F F| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  have d := mul_le_mul_of_nonneg_left hC2 m0
  nlinarith

theorem slab_sq (G : Good f) (d : Mode) (hd : d ≠ 0) (K : ℕ) :
    (stretching f - stretching (res (fun k => ¬ |dot d k| ≤ (K:ℤ)) f)) ^ 2
      ≤ 5 * (2 * K + 1) * gradSq (res (fun k => |dot d k| ≤ (K:ℤ)) f) * gradSq f * lapSq f := by
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := Function.ne_iff.1 hd
  have sym := slab_sym d K
  have sym' : ∀ k, ¬ |dot d (-k)| ≤ (K:ℤ) ↔ ¬ |dot d k| ≤ (K:ℤ) := fun k => not_congr (sym k)
  obtain ⟨a, ha⟩ : ∃ a, a = res (fun k => |dot d k| ≤ (K:ℤ)) f := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = res (fun k => ¬ |dot d k| ≤ (K:ℤ)) f := ⟨_, rfl⟩
  have Ga : Good a := by rw [ha]; exact good_res G _ sym
  have Gb : Good b := by rw [hb]; exact good_res G _ sym'
  have gsp : gradSq f = gradSq a + gradSq b := by rw [ha, hb]; exact grad_res G _ sym
  have lsp : lapSq f = lapSq a + lapSq b := by rw [ha, hb]; exact lap_res G _ sym
  have madd : ∀ p, mat f p = mat a p + mat b p := by
    intro p
    ext i l
    show Sm f i l p = Sm a i l p + Sm b i l p
    refine Sm_add (i3 G) (i3 Ga) (i3 Gb) (fun k c => ?_) i l p
    rw [ha, hb]; exact res_add _ f k c
  obtain ⟨W, hW⟩ : ∃ W, W = Wt d K a := ⟨_, rfl⟩
  have cW : Continuous W := by rw [hW]; exact cont_Wt d K Ga
  have W0 : ∀ p, 0 ≤ W p := fun p => by rw [hW]; exact Real.sqrt_nonneg _
  have KD : ∀ h : Field, Good h → (∫ p, W p * Ssq h p ∂box) ^ 2
      ≤ (∫ p, W p ^ 2 ∂box) * (5 / 8 * gradSq h * lapSq h) := by
    intro h Gh
    refine key_dir j d hj Gh W cW ?_ ?_ ?_ ?_
    · rw [hW]; exact Wt_per1 d K a
    · rw [hW]; exact Wt_per2 d K a
    · rw [hW]; exact Wt_per3 d K a
    · rw [hW]; exact Wt_shift d K a
  have I2 : ∫ p, W p ^ 2 ∂box = (2 * K + 1) * (gradSq a / 2) := by rw [hW]; exact int_Wt_sq d K Ga
  have pt : ∀ p, |(mat f p).det - (mat b p).det| ≤ W p * (Ssq b p + Ssq f p) / 2 := by
    intro p
    have D := det_diff (mat a p) (mat b p) (mat_sym a p) (mat_sym b p) (mat_tr Ga p) (mat_tr Gb p)
    rw [← madd p] at D
    have sa : Real.sqrt (Ssq a p) ≤ W p := by rw [hW, ha]; exact sqrt_Ssq_le d K G p
    have e : ∀ h : Field, ∑ q : Fin 3 × Fin 3, mat h p q.1 q.2 ^ 2 = Ssq h p := fun h => rfl
    rw [e a, e b, e f] at D
    refine D.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact mul_le_mul_of_nonneg_right sa (add_nonneg (Ssq_nn _ _) (Ssq_nn _ _))
  have cf : Continuous fun p => (mat f p).det := cont_det G
  have cb : Continuous fun p => (mat b p).det := cont_det Gb
  have diff : stretching f - stretching b = -4 * ∫ p, ((mat f p).det - (mat b p).det) ∂box := by
    rw [stretch_det G, stretch_det Gb, integral_sub (integrable_box _ cf) (integrable_box _ cb)]
    ring
  have cXb : Continuous fun p => W p * Ssq b p := cW.mul (cont_Ssq Gb)
  have cXf : Continuous fun p => W p * Ssq f p := cW.mul (cont_Ssq G)
  have bnd : |∫ p, ((mat f p).det - (mat b p).det) ∂box|
      ≤ ((∫ p, W p * Ssq b p ∂box) + ∫ p, W p * Ssq f p ∂box) / 2 := by
    have cR : Continuous fun p => W p * (Ssq b p + Ssq f p) / 2 :=
      (cW.mul ((cont_Ssq Gb).add (cont_Ssq G))).div_const 2
    have h1 : |∫ p, ((mat f p).det - (mat b p).det) ∂box| ≤ ∫ p, W p * (Ssq b p + Ssq f p) / 2 ∂box := by
      refine (abs_integral_le_integral_abs).trans ?_
      exact integral_mono (integrable_box _ (cf.sub cb).abs) (integrable_box _ cR) pt
    have e : ∫ p, W p * (Ssq b p + Ssq f p) / 2 ∂box
        = ((∫ p, W p * Ssq b p ∂box) + ∫ p, W p * Ssq f p ∂box) / 2 := by
      rw [← integral_add (integrable_box _ cXb) (integrable_box _ cXf), ← integral_div]
      exact integral_congr_ae (Eventually.of_forall fun p => by ring)
    rw [← e]; exact h1
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (∫ p, W p ^ 2 ∂box) * (5 / 8 * gradSq f * lapSq f) := ⟨_, rfl⟩
  have I0 : 0 ≤ ∫ p, W p ^ 2 ∂box := integral_nonneg fun p => sq_nonneg _
  have Y0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg I0 (mul_nonneg (mul_nonneg (by norm_num) (gnn f)) (lnn f))
  have gb : gradSq b ≤ gradSq f := by have := gnn a; linarith
  have lb : lapSq b ≤ lapSq f := by have := lnn a; linarith
  have X : ∀ h : Field, Good h → gradSq h ≤ gradSq f → lapSq h ≤ lapSq f →
      ∫ p, W p * Ssq h p ∂box ≤ Real.sqrt Y := by
    intro h Gh g1 l1
    refine Real.le_sqrt_of_sq_le ((KD h Gh).trans ?_)
    rw [hY]
    refine mul_le_mul_of_nonneg_left ?_ I0
    exact mul_le_mul (mul_le_mul_of_nonneg_left g1 (by norm_num)) l1 (lnn h)
      (mul_nonneg (by norm_num) (gnn f))
  have small : |∫ p, ((mat f p).det - (mat b p).det) ∂box| ≤ Real.sqrt Y := by
    have x1 := X b Gb gb lb
    have x2 := X f G le_rfl le_rfl
    linarith
  have sqr : (∫ p, ((mat f p).det - (mat b p).det) ∂box) ^ 2 ≤ Y := by
    have := pow_le_pow_left₀ (abs_nonneg _) small 2
    rwa [sq_abs, Real.sq_sqrt Y0] at this
  rw [← hb, ← ha, diff]
  have fin : 16 * Y = 5 * (2 * K + 1) * gradSq a * gradSq f * lapSq f := by
    rw [hY, I2]; ring
  calc (-4 * ∫ p, ((mat f p).det - (mat b p).det) ∂box) ^ 2
      = 16 * (∫ p, ((mat f p).det - (mat b p).det) ∂box) ^ 2 := by ring
    _ ≤ 16 * Y := mul_le_mul_of_nonneg_left sqr (by norm_num)
    _ = _ := fin

def surv (d : ℕ → Mode) (K n : ℕ) (k : Mode) : Prop := ∀ m < n, ¬ |dot (d m) k| ≤ (K:ℤ)

instance (d : ℕ → Mode) (K n : ℕ) : DecidablePred (surv d K n) := fun k => by
  unfold surv; infer_instance

def rest (d : ℕ → Mode) (K n : ℕ) (f : Field) : Field := res (surv d K n) f

lemma surv_sym (d : ℕ → Mode) (K n : ℕ) (k : Mode) : surv d K n (-k) ↔ surv d K n k := by
  unfold surv
  simp only [dot_neg, abs_neg]

lemma good_rest (G : Good f) (d : ℕ → Mode) (K n : ℕ) : Good (rest d K n f) :=
  good_res G _ (surv_sym d K n)

lemma rest_zero (d : ℕ → Mode) (K : ℕ) (f : Field) : rest d K 0 f = f := by
  funext k a
  have : surv d K 0 k := fun m hm => absurd hm (Nat.not_lt_zero m)
  simp [rest, res, this]

lemma rest_succ (d : ℕ → Mode) (K n : ℕ) (f : Field) :
    rest d K (n + 1) f = res (fun k => ¬ |dot (d n) k| ≤ (K:ℤ)) (rest d K n f) := by
  funext k a
  have key : surv d K (n + 1) k ↔ (¬ |dot (d n) k| ≤ (K:ℤ)) ∧ surv d K n k := by
    constructor
    · intro H
      exact ⟨H n (Nat.lt_succ_self n), fun m hm => H m (Nat.lt_succ_of_lt hm)⟩
    · rintro ⟨h1, h2⟩ m hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h | h
      · exact h2 m h
      · rw [h]; exact h1
  unfold rest res
  by_cases h1 : ¬ |dot (d n) k| ≤ (K:ℤ)
  · by_cases h2 : surv d K n k
    · rw [if_pos (key.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]
    · rw [if_neg (fun H => h2 (key.1 H).2), if_pos h1, if_neg h2]
  · rw [if_neg (fun H => h1 (key.1 H).1), if_neg h1]

lemma grad_rest_le (G : Good f) (d : ℕ → Mode) (K n : ℕ) : gradSq (rest d K n f) ≤ gradSq f := by
  have h := grad_res G (surv d K n) (surv_sym d K n)
  have := gnn (res (fun k => ¬ surv d K n k) f)
  unfold rest; linarith

lemma lap_rest_le (G : Good f) (d : ℕ → Mode) (K n : ℕ) : lapSq (rest d K n f) ≤ lapSq f := by
  have h := lap_res G (surv d K n) (surv_sym d K n)
  have := lnn (res (fun k => ¬ surv d K n k) f)
  unfold rest; linarith

theorem planes_sq (G : Good f) (d : ℕ → Mode) (hd : ∀ m, d m ≠ 0) (K n : ℕ) :
    (stretching f - stretching (rest d K n f)) ^ 2
      ≤ 5 * n * (2 * K + 1) * (gradSq f - gradSq (rest d K n f)) * gradSq f * lapSq f := by
  obtain ⟨c, hc⟩ : ∃ c, c = 5 * (2 * (K:ℝ) + 1) * gradSq f * lapSq f := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun m => gradSq (rest d K m f) - gradSq (rest d K (m+1) f) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by
    rw [hc]; exact mul_nonneg (mul_nonneg (by positivity) (gnn f)) (lnn f)
  have step : ∀ m, (stretching (rest d K m f) - stretching (rest d K (m+1) f)) ^ 2 ≤ c * a m ∧ 0 ≤ a m := by
    intro m
    have Gm := good_rest G d K m
    have S := slab_sq Gm (d m) (hd m) K
    have split := grad_res Gm (fun k => |dot (d m) k| ≤ (K:ℤ)) (slab_sym (d m) K)
    rw [← rest_succ] at S split
    have am : a m = gradSq (res (fun k => |dot (d m) k| ≤ (K:ℤ)) (rest d K m f)) := by
      rw [ha]; show _ - _ = _; linarith
    have a0 : 0 ≤ a m := by rw [am]; exact gnn _
    refine ⟨S.trans ?_, a0⟩
    rw [← am, hc]
    have g1 := grad_rest_le G d K m
    have l1 := lap_rest_le G d K m
    have : 5 * (2 * (K:ℝ) + 1) * a m * gradSq (rest d K m f) * lapSq (rest d K m f)
        ≤ 5 * (2 * (K:ℝ) + 1) * a m * gradSq f * lapSq f :=
      mul_le_mul (mul_le_mul_of_nonneg_left g1 (mul_nonneg (by positivity) a0)) l1 (lnn _)
        (mul_nonneg (mul_nonneg (by positivity) a0) (gnn f))
    linarith
  have tele : ∑ m ∈ Finset.range n, a m = gradSq f - gradSq (rest d K n f) := by
    rw [ha, Finset.sum_range_sub' (fun m => gradSq (rest d K m f)) n, rest_zero]
  have teleS : ∑ m ∈ Finset.range n, (stretching (rest d K m f) - stretching (rest d K (m+1) f))
      = stretching f - stretching (rest d K n f) := by
    rw [Finset.sum_range_sub' (fun m => stretching (rest d K m f)) n, rest_zero]
  have CS := sq_sum_le_card_mul_sum_sq (s := Finset.range n)
    (f := fun m => stretching (rest d K m f) - stretching (rest d K (m+1) f))
  rw [teleS, Finset.card_range] at CS
  have bnd : ∑ m ∈ Finset.range n, (stretching (rest d K m f) - stretching (rest d K (m+1) f)) ^ 2
      ≤ c * (gradSq f - gradSq (rest d K n f)) := by
    rw [← tele, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => (step m).1
  refine (CS.trans (mul_le_mul_of_nonneg_left bnd (Nat.cast_nonneg n))).trans (le_of_eq ?_)
  rw [hc]; ring

theorem planes_log_rate (G : Good f) (G0 : 0 < gradSq f) (d : ℕ → Mode) (hd : ∀ m, d m ≠ 0) (K n : ℕ) :
    (2 * stretching f - 2 * lapSq f) / gradSq f
      ≤ (2 * stretching (rest d K n f) - lapSq f) / gradSq f
        + 5 * n * (2 * K + 1) * (gradSq f - gradSq (rest d K n f)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = 5 * n * (2 * (K:ℝ) + 1) * (gradSq f - gradSq (rest d K n f)) := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by
    rw [ha]; exact mul_nonneg (by positivity) (sub_nonneg.2 (grad_rest_le G d K n))
  have P := planes_sq G d hd K n
  rw [← ha] at P
  have H0 := lnn f
  have g0 := gnn f
  have key : 2 * (stretching f - stretching (rest d K n f)) ≤ lapSq f + a * gradSq f := by
    have h : (2 * (stretching f - stretching (rest d K n f))) ^ 2 ≤ (lapSq f + a * gradSq f) ^ 2 := by
      nlinarith [sq_nonneg (lapSq f - a * gradSq f)]
    have := abs_le_of_sq_le_sq h (add_nonneg H0 (mul_nonneg a0 g0))
    exact (le_abs_self _).trans this
  rw [← ha, div_add' _ _ _ G0.ne', div_le_div_iff_of_pos_right G0]
  linarith

theorem axis_log_rate (G : Good f) (G0 : 0 < gradSq f) (i : Fin 3) {δ : ℝ} (δ0 : 0 < δ) :
    (2 * stretching f - 2 * lapSq f) / gradSq f
      ≤ (2 * stretching (fl i f) - (2 - δ) * lapSq f) / gradSq f + 5 / δ * gradSq (mn i f) := by
  have P := stretching_minus_fluct i G
  have H0 := lnn f
  have g0 := gnn f
  have a0 := gnn (mn i f)
  have key : 2 * (stretching f - stretching (fl i f)) ≤ δ * lapSq f + 5 / δ * gradSq (mn i f) * gradSq f := by
    have h : (2 * (stretching f - stretching (fl i f))) ^ 2
        ≤ (δ * lapSq f + 5 / δ * gradSq (mn i f) * gradSq f) ^ 2 := by
      have e : (δ * lapSq f + 5 / δ * gradSq (mn i f) * gradSq f) ^ 2
          = (δ * lapSq f - 5 / δ * gradSq (mn i f) * gradSq f) ^ 2
            + 4 * (5 * gradSq (mn i f) * gradSq f * lapSq f) := by
        field_simp
        ring
      rw [e]
      nlinarith [sq_nonneg (δ * lapSq f - 5 / δ * gradSq (mn i f) * gradSq f)]
    have := abs_le_of_sq_le_sq h (add_nonneg (mul_nonneg δ0.le H0)
      (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) δ0.le) a0) g0))
    exact (le_abs_self _).trans this
  rw [div_add' _ _ _ G0.ne', div_le_div_iff_of_pos_right G0]
  linarith

theorem min_log_rate (G : Good f) (G0 : 0 < gradSq f) {δ : ℝ} (δ0 : 0 < δ) :
    (2 * stretching f - 2 * lapSq f) / gradSq f
      ≤ (2 * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 3 => stretching (fl i f))
          - (2 - δ) * lapSq f) / gradSq f
        + 5 / δ * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 => gradSq (mn i f)) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin 3 => stretching (fl i f))
  have A := axis_log_rate G G0 i δ0
  have le : gradSq (mn i f) ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 => gradSq (mn i f)) :=
    Finset.le_sup' (fun i : Fin 3 => gradSq (mn i f)) (Finset.mem_univ i)
  rw [hi]
  exact A.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left le (div_nonneg (by norm_num) δ0.le)))

end Jacobs.Geometry.Slab
