import E37P31_Identity_v1

set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open Jacobs.Geometry.Periodic
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Lady

lemma int_unit_eq (f : ℝ → ℝ) : ∫ s, f s ∂Periodic.unit = ∫ s in (0:ℝ)..1, f s := by
  unfold Periodic.unit; rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

lemma int_cont (f : ℝ → ℝ) (c : Continuous f) : Integrable f Periodic.unit := c.integrableOn_Icc

lemma cont_int {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    (F : X → ℝ → ℝ) (h : Continuous (Function.uncurry F)) : Continuous fun x => ∫ y, F x y ∂Periodic.unit := by
  unfold Periodic.unit
  exact continuous_parametric_integral_of_continuous h isCompact_Icc

lemma int2 (G : ℝ × ℝ → ℝ) (c : Continuous G) : Integrable G (Periodic.unit.prod Periodic.unit) := by
  have e : Periodic.unit.prod Periodic.unit = (volume : Measure (ℝ × ℝ)).restrict (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
    unfold Periodic.unit; rw [Measure.prod_restrict]; rfl
  rw [e]
  exact c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma swap2 (F : ℝ → ℝ → ℝ) (c : Continuous (Function.uncurry F)) :
    ∫ x, ∫ y, F x y ∂Periodic.unit ∂Periodic.unit = ∫ y, ∫ x, F x y ∂Periodic.unit ∂Periodic.unit :=
  integral_integral_swap (int2 _ c)

lemma box_iter (F : R3 → ℝ) (c : Continuous F) :
    ∫ p, F p ∂box = ∫ x, ∫ y, ∫ z, F (x, y, z) ∂Periodic.unit ∂Periodic.unit ∂Periodic.unit := by
  have h := integrable_box F c
  unfold box at h ⊢
  rw [integral_prod _ h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact integral_prod _ (int2 (fun q => F (x, q)) (c.comp (continuous_const.prodMk continuous_id)))

lemma one_dim {h h' : ℝ → ℝ} (per : Function.Periodic h 1) (d : ∀ x, HasDerivAt h (h' x) x)
    (c' : Continuous h') (x : ℝ) :
    h x ^ 2 ≤ (∫ s, h s ^ 2 ∂Periodic.unit) + 2 * ∫ s, |h s * h' s| ∂Periodic.unit := by
  have c : Continuous h := continuous_iff_continuousAt.2 fun x => (d x).continuousAt
  have per' : Function.Periodic h' 1 := fun x => by
    have a := (d (x + 1)).comp_add_const x 1
    have e : (fun y => h (y + 1)) = h := funext per
    rw [e] at a
    exact a.unique (d x)
  have p2 : Function.Periodic (fun s => h s ^ 2) 1 := fun s => by simp only [per s]
  have p3 : Function.Periodic (fun s => |h s * h' s|) 1 := fun s => by simp only [per s, per' s]
  have shift : ∀ F : ℝ → ℝ, Function.Periodic F 1 → ∫ s in (x - 1)..x, F s = ∫ s, F s ∂Periodic.unit := by
    intro F p
    rw [int_unit_eq]
    have := p.intervalIntegral_add_eq (x - 1) 0
    simpa using this
  obtain ⟨x0, m0, min0⟩ := (isCompact_Icc (a := x - 1) (b := x)).exists_isMinOn
    (nonempty_Icc.2 (by linarith)) (f := fun s => h s ^ 2) (c.pow 2).continuousOn
  have A : h x0 ^ 2 ≤ ∫ s in (x - 1)..x, h s ^ 2 := by
    have := intervalIntegral.integral_mono_on (a := x - 1) (b := x) (μ := volume) (f := fun _ => h x0 ^ 2)
      (g := fun s => h s ^ 2) (by linarith) intervalIntegrable_const ((c.pow 2).intervalIntegrable _ _)
      (fun s hs => min0 hs)
    simpa using this
  have i0 : Continuous fun s => 2 * (h s * h' s) := continuous_const.mul (c.mul c')
  have B : h x ^ 2 - h x0 ^ 2 = ∫ s in x0..x, 2 * (h s * h' s) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => h s ^ 2) (f' := fun s => 2 * (h s * h' s))
      (fun s _ => ((d s).pow 2).congr_deriv (by push_cast; ring)) (i0.intervalIntegrable _ _)]
  have C : ∫ s in x0..x, 2 * (h s * h' s) ≤ ∫ s in (x - 1)..x, 2 * |h s * h' s| := by
    have i1 : Continuous fun s => 2 * (h s * h' s) := continuous_const.mul (c.mul c')
    have i2 : Continuous fun s => 2 * |h s * h' s| := continuous_const.mul (c.mul c').abs
    calc ∫ s in x0..x, 2 * (h s * h' s) ≤ ∫ s in x0..x, 2 * |h s * h' s| :=
          intervalIntegral.integral_mono_on m0.2 (i1.intervalIntegrable _ _) (i2.intervalIntegrable _ _)
            fun s _ => mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ ≤ ∫ s in (x - 1)..x, 2 * |h s * h' s| :=
          intervalIntegral.integral_mono_interval m0.1 m0.2 le_rfl
            (Eventually.of_forall fun s => mul_nonneg (by norm_num) (abs_nonneg _)) (i2.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul (2:ℝ) (fun s => |h s * h' s|), shift _ p3] at C
  rw [shift _ p2] at A
  linarith

lemma cs {α : Type*} [MeasurableSpace α] {μ : Measure α} (f h : α → ℝ) (i1 : Integrable (fun a => f a ^ 2) μ)
    (i2 : Integrable (fun a => h a ^ 2) μ) (i3 : Integrable (fun a => f a * h a) μ) :
    (∫ a, f a * h a ∂μ) ^ 2 ≤ (∫ a, f a ^ 2 ∂μ) * ∫ a, h a ^ 2 ∂μ := by
  have q : ∀ t : ℝ, 0 ≤ (∫ a, f a ^ 2 ∂μ) * (t * t) + (-2 * ∫ a, f a * h a ∂μ) * t + ∫ a, h a ^ 2 ∂μ := by
    intro t
    have e : (fun a => (t * f a - h a) ^ 2) = fun a => (t * t) * f a ^ 2 - (2 * t) * (f a * h a) + h a ^ 2 :=
      funext fun a => by ring
    have k : 0 ≤ ∫ a, (t * f a - h a) ^ 2 ∂μ := integral_nonneg fun a => sq_nonneg _
    have s : Integrable (fun a => (t * t) * f a ^ 2 - (2 * t) * (f a * h a)) μ :=
      (i1.const_mul _).sub (i3.const_mul _)
    rw [e, integral_add s i2, integral_sub (i1.const_mul _) (i3.const_mul _), integral_const_mul,
      integral_const_mul] at k
    linarith
  have d := discrim_le_zero q
  unfold discrim at d
  nlinarith

variable {ι : Type*} [Fintype ι]

structure Fam (g g1 g2 : ι → R3 → ℝ) : Prop where
  c : ∀ i, Continuous (g i)
  c1 : ∀ i, Continuous (g1 i)
  c2 : ∀ i, Continuous (g2 i)
  d1 : ∀ i x y z, HasDerivAt (fun t => g i (t, y, z)) (g1 i (x, y, z)) x
  d2 : ∀ i x y z, HasDerivAt (fun t => g i (x, t, z)) (g2 i (x, y, z)) y
  p1 : ∀ i y z, Function.Periodic (fun t => g i (t, y, z)) 1
  p2 : ∀ i x z, Function.Periodic (fun t => g i (x, t, z)) 1

def sq (g : ι → R3 → ℝ) (p : R3) : ℝ := ∑ i, g i p ^ 2
def pr (g g' : ι → R3 → ℝ) (p : R3) : ℝ := ∑ i, |g i p * g' i p|
def Phi (g : ι → R3 → ℝ) (x y : ℝ) : ℝ := ∫ z, sq g (x, y, z) ∂Periodic.unit

lemma cont_sq {g : ι → R3 → ℝ} (c : ∀ i, Continuous (g i)) : Continuous (sq g) :=
  continuous_finsetSum _ fun i _ => (c i).pow 2

lemma cont_pr {g g' : ι → R3 → ℝ} (c : ∀ i, Continuous (g i)) (c' : ∀ i, Continuous (g' i)) :
    Continuous (pr g g') := continuous_finsetSum _ fun i _ => ((c i).mul (c' i)).abs

lemma sq_nn (g : ι → R3 → ℝ) (p : R3) : 0 ≤ sq g p := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma Phi_nn (g : ι → R3 → ℝ) (x y : ℝ) : 0 ≤ Phi g x y := integral_nonneg fun _ => sq_nn _ _

lemma cont_Phi {g : ι → R3 → ℝ} (c : ∀ i, Continuous (g i)) : Continuous fun q : ℝ × ℝ => Phi g q.1 q.2 := by
  refine cont_int (fun (q : ℝ × ℝ) z => sq g (q.1, q.2, z)) ?_
  exact (cont_sq c).comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

lemma pr_le {g g' : ι → R3 → ℝ} (c : ∀ i, Continuous (g i)) (c' : ∀ i, Continuous (g' i)) :
    ∫ p, pr g g' p ∂box ≤ Real.sqrt (∫ p, sq g p ∂box) * Real.sqrt (∫ p, sq g' p ∂box) := by
  have a : Continuous fun p => Real.sqrt (sq g p) := (cont_sq c).sqrt
  have b : Continuous fun p => Real.sqrt (sq g' p) := (cont_sq c').sqrt
  have h1 : ∫ p, pr g g' p ∂box ≤ ∫ p, Real.sqrt (sq g p) * Real.sqrt (sq g' p) ∂box := by
    refine integral_mono (integrable_box _ (cont_pr c c')) (integrable_box _ (a.mul b)) fun p => ?_
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |g i p|) (fun i => |g' i p|)
    simp only [sq_abs] at h
    unfold pr sq
    simpa only [abs_mul] using h
  have h2 := cs (μ := box) (fun p => Real.sqrt (sq g p)) (fun p => Real.sqrt (sq g' p))
    (integrable_box _ (a.pow 2)) (integrable_box _ (b.pow 2)) (integrable_box _ (a.mul b))
  have ea : (fun p => Real.sqrt (sq g p) ^ 2) = sq g := funext fun p => Real.sq_sqrt (sq_nn _ _)
  have eb : (fun p => Real.sqrt (sq g' p) ^ 2) = sq g' := funext fun p => Real.sq_sqrt (sq_nn _ _)
  rw [ea, eb] at h2
  have n : 0 ≤ ∫ p, Real.sqrt (sq g p) * Real.sqrt (sq g' p) ∂box :=
    integral_nonneg fun p => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_mul (integral_nonneg fun p => sq_nn g p)]
  exact h1.trans (Real.le_sqrt_of_sq_le h2)

lemma arith {A B1 B2 B : ℝ} (A0 : 0 ≤ A) (B10 : 0 ≤ B1) (B20 : 0 ≤ B2) (P : 4 * π ^ 2 * A ≤ B)
    (S : B1 + B2 ≤ B) : (A + 2 * (Real.sqrt A * Real.sqrt B1)) * (A + 2 * (Real.sqrt A * Real.sqrt B2))
      ≤ 5 / 2 * A * B := by
  have B0 : 0 ≤ B := le_trans (add_nonneg B10 B20) S
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt A := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ a, a = Real.sqrt B1 := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ a, a = Real.sqrt B2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ a, a = Real.sqrt B := ⟨_, rfl⟩
  have eA : A = a ^ 2 := by rw [ha, Real.sq_sqrt A0]
  have e1 : B1 = b1 ^ 2 := by rw [hb1, Real.sq_sqrt B10]
  have e2 : B2 = b2 ^ 2 := by rw [hb2, Real.sq_sqrt B20]
  have eB : B = b ^ 2 := by rw [hb, Real.sq_sqrt B0]
  have a0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg _
  have b10 : 0 ≤ b1 := hb1 ▸ Real.sqrt_nonneg _
  have b20 : 0 ≤ b2 := hb2 ▸ Real.sqrt_nonneg _
  have b0 : 0 ≤ b := hb ▸ Real.sqrt_nonneg _
  rw [← ha, ← hb1, ← hb2, eA, eB]
  rw [eA, eB] at P
  rw [e1, e2, eB] at S
  have pia : 2 * π * a ≤ b := by
    have h : (2 * π * a) ^ 2 ≤ b ^ 2 := by nlinarith
    have := abs_le_of_sq_le_sq h b0
    exact (le_abs_self _).trans this
  have a6 : a ≤ 0.1593 * b := by
    have := Real.pi_gt_d2
    nlinarith
  have s2 : b1 + b2 ≤ 1.4143 * b := by
    have h : (b1 + b2) ^ 2 ≤ (1.4143 * b) ^ 2 := by nlinarith [sq_nonneg (b1 - b2)]
    have := abs_le_of_sq_le_sq h (by positivity)
    exact (le_abs_self _).trans this
  have m : (a + 2 * b1) * (a + 2 * b2) ≤ (a + b1 + b2) ^ 2 := by nlinarith [sq_nonneg (b1 - b2)]
  have t : (a + b1 + b2) ^ 2 ≤ (1.5736 * b) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have u : (a + 2 * b1) * (a + 2 * b2) ≤ 5 / 2 * b ^ 2 := by nlinarith [sq_nonneg b]
  have := mul_le_mul_of_nonneg_left u (sq_nonneg a)
  nlinarith

theorem lady {g g1 g2 : ι → R3 → ℝ} (F : Fam g g1 g2) (B : ℝ)
    (P : 4 * π ^ 2 * ∫ p, sq g p ∂box ≤ B)
    (S : (∫ p, sq g1 p ∂box) + ∫ p, sq g2 p ∂box ≤ B) :
    ∫ x, ∫ y, Phi g x y ^ 2 ∂Periodic.unit ∂Periodic.unit ≤ 5 / 2 * (∫ p, sq g p ∂box) * B := by
  set F1 : R3 → ℝ := fun p => sq g p + 2 * pr g g1 p with hF1
  set F2 : R3 → ℝ := fun p => sq g p + 2 * pr g g2 p with hF2
  have cF1 : Continuous F1 := (cont_sq F.c).add (continuous_const.mul (cont_pr F.c F.c1))
  have cF2 : Continuous F2 := (cont_sq F.c).add (continuous_const.mul (cont_pr F.c F.c2))
  set M1 : ℝ → ℝ := fun y => ∫ x, ∫ z, F1 (x, y, z) ∂Periodic.unit ∂Periodic.unit with hM1
  set M2 : ℝ → ℝ := fun x => ∫ y, ∫ z, F2 (x, y, z) ∂Periodic.unit ∂Periodic.unit with hM2
  have c13 : Continuous fun q : ℝ × ℝ => ∫ z, F1 (q.2, q.1, z) ∂Periodic.unit := by
    refine cont_int (fun (q : ℝ × ℝ) z => F1 (q.2, q.1, z)) ?_
    exact cF1.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have c23 : Continuous fun q : ℝ × ℝ => ∫ z, F2 (q.1, q.2, z) ∂Periodic.unit := by
    refine cont_int (fun (q : ℝ × ℝ) z => F2 (q.1, q.2, z)) ?_
    exact cF2.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have cM1 : Continuous M1 := cont_int (fun y x => ∫ z, F1 (x, y, z) ∂Periodic.unit) c13
  have cM2 : Continuous M2 := cont_int (fun x y => ∫ z, F2 (x, y, z) ∂Periodic.unit) c23
  have sum1 : ∀ x y z, sq g (x, y, z) ≤ ∫ s, F1 (s, y, z) ∂Periodic.unit := by
    intro x y z
    have cl : ∀ i, Continuous fun s => g i (s, y, z) := fun i => (F.c i).comp (continuous_id.prodMk continuous_const)
    have cl1 : ∀ i, Continuous fun s => g1 i (s, y, z) := fun i => (F.c1 i).comp (continuous_id.prodMk continuous_const)
    have one : ∀ i, g i (x, y, z) ^ 2 ≤ ∫ s, (g i (s, y, z) ^ 2 + 2 * |g i (s, y, z) * g1 i (s, y, z)|) ∂Periodic.unit := by
      intro i
      have h := one_dim (h := fun s => g i (s, y, z)) (h' := fun s => g1 i (s, y, z)) (F.p1 i y z)
        (fun s => F.d1 i s y z) (cl1 i) x
      have a1 : Integrable (fun s => g i (s, y, z) ^ 2) Periodic.unit := int_cont _ ((cl i).pow 2)
      have a2 : Integrable (fun s => 2 * |g i (s, y, z) * g1 i (s, y, z)|) Periodic.unit :=
        int_cont _ (continuous_const.mul ((cl i).mul (cl1 i)).abs)
      rw [integral_add a1 a2, integral_const_mul]
      exact h
    have e : (fun s => F1 (s, y, z)) = fun s => ∑ i, (g i (s, y, z) ^ 2 + 2 * |g i (s, y, z) * g1 i (s, y, z)|) :=
      funext fun s => by simp only [hF1, sq, pr, Finset.sum_add_distrib, Finset.mul_sum]
    have a3 : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun s => g i (s, y, z) ^ 2 + 2 * |g i (s, y, z) * g1 i (s, y, z)|) Periodic.unit :=
      fun i _ => int_cont _ (((cl i).pow 2).add (continuous_const.mul ((cl i).mul (cl1 i)).abs))
    rw [e, integral_finsetSum _ a3]
    exact Finset.sum_le_sum fun i _ => one i
  have sum2 : ∀ x y z, sq g (x, y, z) ≤ ∫ t, F2 (x, t, z) ∂Periodic.unit := by
    intro x y z
    have cl : ∀ i, Continuous fun t => g i (x, t, z) := fun i =>
      (F.c i).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have cl1 : ∀ i, Continuous fun t => g2 i (x, t, z) := fun i =>
      (F.c2 i).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have one : ∀ i, g i (x, y, z) ^ 2 ≤ ∫ t, (g i (x, t, z) ^ 2 + 2 * |g i (x, t, z) * g2 i (x, t, z)|) ∂Periodic.unit := by
      intro i
      have h := one_dim (h := fun t => g i (x, t, z)) (h' := fun t => g2 i (x, t, z)) (F.p2 i x z)
        (fun t => F.d2 i x t z) (cl1 i) y
      have a1 : Integrable (fun t => g i (x, t, z) ^ 2) Periodic.unit := int_cont _ ((cl i).pow 2)
      have a2 : Integrable (fun t => 2 * |g i (x, t, z) * g2 i (x, t, z)|) Periodic.unit :=
        int_cont _ (continuous_const.mul ((cl i).mul (cl1 i)).abs)
      rw [integral_add a1 a2, integral_const_mul]
      exact h
    have e : (fun t => F2 (x, t, z)) = fun t => ∑ i, (g i (x, t, z) ^ 2 + 2 * |g i (x, t, z) * g2 i (x, t, z)|) :=
      funext fun t => by simp only [hF2, sq, pr, Finset.sum_add_distrib, Finset.mul_sum]
    have a3 : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun t => g i (x, t, z) ^ 2 + 2 * |g i (x, t, z) * g2 i (x, t, z)|) Periodic.unit :=
      fun i _ => int_cont _ (((cl i).pow 2).add (continuous_const.mul ((cl i).mul (cl1 i)).abs))
    rw [e, integral_finsetSum _ a3]
    exact Finset.sum_le_sum fun i _ => one i
  have cz : ∀ x y, Continuous fun z => sq g (x, y, z) := fun x y =>
    (cont_sq F.c).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have le1 : ∀ x y, Phi g x y ≤ M1 y := by
    intro x y
    have c : Continuous (Function.uncurry fun s z => F1 (s, y, z)) :=
      cF1.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    have i : Continuous fun z => ∫ s, F1 (s, y, z) ∂Periodic.unit :=
      cont_int (fun z s => F1 (s, y, z)) (cF1.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst)))
    show Phi g x y ≤ ∫ s, ∫ z, F1 (s, y, z) ∂Periodic.unit ∂Periodic.unit
    rw [swap2 (fun s z => F1 (s, y, z)) c]
    exact integral_mono (int_cont _ (cz x y)) (int_cont _ i) fun z => sum1 x y z
  have le2 : ∀ x y, Phi g x y ≤ M2 x := by
    intro x y
    have c : Continuous (Function.uncurry fun t z => F2 (x, t, z)) :=
      cF2.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
    have i : Continuous fun z => ∫ t, F2 (x, t, z) ∂Periodic.unit :=
      cont_int (fun z t => F2 (x, t, z)) (cF2.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst)))
    show Phi g x y ≤ ∫ t, ∫ z, F2 (x, t, z) ∂Periodic.unit ∂Periodic.unit
    rw [swap2 (fun t z => F2 (x, t, z)) c]
    exact integral_mono (int_cont _ (cz x y)) (int_cont _ i) fun z => sum2 x y z
  have cP := cont_Phi (g := g) F.c
  have cPx : ∀ x, Continuous fun y => Phi g x y := fun x => cP.comp (continuous_const.prodMk continuous_id)
  have M10 : ∀ y, 0 ≤ M1 y := fun y => (Phi_nn g 0 y).trans (le1 0 y)
  have M20 : ∀ x, 0 ≤ M2 x := fun x => (Phi_nn g x 0).trans (le2 x 0)
  have outer : Continuous fun x => ∫ y, Phi g x y ^ 2 ∂Periodic.unit :=
    cont_int (fun x y => Phi g x y ^ 2) (cP.pow 2)
  have step : ∫ x, ∫ y, Phi g x y ^ 2 ∂Periodic.unit ∂Periodic.unit ≤ ∫ x, M2 x * (∫ y, M1 y ∂Periodic.unit) ∂Periodic.unit := by
    refine integral_mono (int_cont _ outer) (int_cont _ (cM2.mul continuous_const)) fun x => ?_
    show ∫ y, Phi g x y ^ 2 ∂Periodic.unit ≤ M2 x * ∫ y, M1 y ∂Periodic.unit
    rw [← integral_const_mul]
    refine integral_mono (int_cont _ ((cPx x).pow 2)) (int_cont _ (continuous_const.mul cM1)) fun y => ?_
    show Phi g x y ^ 2 ≤ M2 x * M1 y
    rw [pow_two]
    exact mul_le_mul (le2 x y) (le1 x y) (Phi_nn g x y) (M20 x)
  rw [integral_mul_const] at step
  have E2 : ∫ x, M2 x ∂Periodic.unit = ∫ p, F2 p ∂box := (box_iter F2 cF2).symm
  have E1 : ∫ y, M1 y ∂Periodic.unit = ∫ p, F1 p ∂box := by
    rw [box_iter F1 cF1]
    exact swap2 (fun y x => ∫ z, F1 (x, y, z) ∂Periodic.unit) c13
  have split : ∀ g' : ι → R3 → ℝ, (∀ i, Continuous (g' i)) →
      ∫ p, (sq g p + 2 * pr g g' p) ∂box = (∫ p, sq g p ∂box) + 2 * ∫ p, pr g g' p ∂box := by
    intro g' c'
    have a1 : Integrable (sq g) box := integrable_box _ (cont_sq F.c)
    have a2 : Integrable (fun p => 2 * pr g g' p) box := integrable_box _ (continuous_const.mul (cont_pr F.c c'))
    rw [integral_add a1 a2, integral_const_mul]
  rw [E1, E2, hF1, hF2, split g1 F.c1, split g2 F.c2] at step
  have A0 : 0 ≤ ∫ p, sq g p ∂box := integral_nonneg fun p => sq_nn _ _
  have B10 : 0 ≤ ∫ p, sq g1 p ∂box := integral_nonneg fun p => sq_nn _ _
  have B20 : 0 ≤ ∫ p, sq g2 p ∂box := integral_nonneg fun p => sq_nn _ _
  have q1 := pr_le F.c F.c1
  have q2 := pr_le F.c F.c2
  have n1 : 0 ≤ ∫ p, pr g g1 p ∂box := integral_nonneg fun p => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have n2 : 0 ≤ ∫ p, pr g g2 p ∂box := integral_nonneg fun p => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine step.trans (le_trans ?_ (arith A0 B20 B10 P (by linarith)))
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)

end Jacobs.Geometry.Lady
