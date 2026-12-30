import E37P65_Cyclic_v1
import E37P36_Split_v2
import E37P62_Plane_v1

set_option autoImplicit false
set_option linter.all false

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation
open Jacobs.Geometry.HighSelf (em rho be dotm)
open Jacobs.Geometry.Pair (C3 pr pairv Tp)
open Jacobs.Geometry.Cyclic
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Eigen

local notation "⟪" x ", " y "⟫" => inner ℂ x y

lemma nonlin_pairs {u : Field} (hd : DivFree u) (se : Summable (em u)) (k : Mode) :
    vE (nonlin u k) = ((π : ℂ) * Complex.I) • ∑' j, pairv (kv k) (vE (u j)) (vE (u (k - j))) := by
  obtain ⟨F, hF⟩ : ∃ F : Mode → C3, F = fun j => ⟪kv k, vE (u j)⟫ • vE (u (k - j)) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Mode → C3, H = fun j => ⟪kv k, vE (u (k - j))⟫ • vE (u j) := ⟨_, rfl⟩
  have bound : ∀ j, ‖F j‖ ≤ (‖kv k‖ * ∑' i, em u i) * em u (k - j) := by
    intro j
    rw [hF]
    show ‖⟪kv k, vE (u j)⟫ • vE (u (k - j))‖ ≤ _
    rw [norm_smul, norm_vE]
    refine mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans ?_) (Jacobs.Geometry.HighSelf.em_nn _ _)
    rw [norm_vE]
    exact mul_le_mul_of_nonneg_left (se.le_tsum j fun _ _ => Jacobs.Geometry.HighSelf.em_nn _ _) (norm_nonneg _)
  have sF : Summable F :=
    Summable.of_norm_bounded ((se.comp_injective (Equiv.subLeft k).injective).mul_left _) bound
  have hFH : ∀ j, H j = F (k - j) := fun j => by rw [hF, hH]; simp only [sub_sub_cancel]
  have sH : Summable H := by
    rw [show H = F ∘ (Equiv.subLeft k) from funext hFH]; exact (Equiv.subLeft k).summable_iff.2 sF
  have tHF : ∑' j, H j = ∑' j, F j := by
    rw [tsum_congr hFH]; exact (Equiv.subLeft k).tsum_eq F
  have G : vE (nonlin u k) = (2 * π * Complex.I) • ∑' j, F j := by
    refine PiLp.ext fun a => ?_
    have m := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 3 => ℂ) a).map_tsum sF
    simp only [PiLp.proj_apply] at m
    rw [PiLp.smul_apply, m, vE_apply, smul_eq_mul]
    unfold nonlin
    congr 1
    refine tsum_congr fun j => ?_
    rw [hF]
    show _ = (⟪kv k, vE (u j)⟫ • vE (u (k - j))) a
    rw [PiLp.smul_apply, vE_apply, smul_eq_mul, inner_kv]
    congr 1
    have e : ∑ i, u j i * (((k - j) i : ℤ) : ℂ)
        = ∑ i, ((k i : ℤ) : ℂ) * u j i - ∑ i, ((j i : ℤ) : ℂ) * u j i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.sub_apply]; push_cast; ring
    rw [e, hd j, sub_zero]
  have p : (fun j => pairv (kv k) (vE (u j)) (vE (u (k - j)))) = fun j => F j + H j := by rw [hF, hH]; rfl
  rw [p, G, sF.tsum_add sH, tHF, ← two_smul ℂ (∑' j, F j), smul_smul]
  congr 1; ring

def eig (B : ℝ) : Field := fun k a =>
  if k = Pi.single (a + 2) 1 then -(Complex.I) * ((B / 2 : ℝ) : ℂ)
  else if k = Pi.single (a + 2) (-1) then Complex.I * ((B / 2 : ℝ) : ℂ)
  else if k = Pi.single (a + 1) 1 ∨ k = Pi.single (a + 1) (-1) then ((B / 2 : ℝ) : ℂ) else 0

lemma eig_out {B : ℝ} {k : Mode} (h : k ∉ Jacobs.Geometry.Cyclic.six) : eig B k = 0 := by
  have o : ∀ (j : Fin 3), k ≠ Pi.single j 1 ∧ k ≠ Pi.single j (-1) := by
    intro j
    constructor
    · intro c; exact h (Finset.mem_image.2 ⟨(j, true), Finset.mem_univ _, by rw [c]; rfl⟩)
    · intro c; exact h (Finset.mem_image.2 ⟨(j, false), Finset.mem_univ _, by rw [c]; rfl⟩)
  funext a
  unfold eig
  rw [if_neg (o _).1, if_neg (o _).2, if_neg (not_or.2 (o _))]
  rfl

lemma ne_sign (j : Fin 3) : (Pi.single j (1:ℤ) : Mode) ≠ Pi.single j (-1) := by
  intro h
  have := congrFun h j
  rw [Pi.single_eq_same, Pi.single_eq_same] at this
  exact absurd this (by norm_num)

lemma eig_smul (c B : ℝ) (k : Mode) (a : Fin 3) : eig (c * B) k a = (c : ℂ) * eig B k a := by
  unfold eig
  split_ifs <;> push_cast <;> ring

lemma eig_sub (B C : ℝ) : eig B - eig C = eig (B - C) := by
  funext k a
  simp only [Pi.sub_apply]
  unfold eig
  split_ifs <;> push_cast <;> ring

lemma data_eig (B : ℝ) : Data (eig B) where
  smooth r i := summable_of_ne_finset_zero (s := Jacobs.Geometry.Cyclic.six) fun k h => by simp [eig_out h]
  div k := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have n2 : ∀ a : Fin 3, a ≠ a + 2 := by decide
    have n1 : ∀ a : Fin 3, a ≠ a + 1 := by decide
    have z2 : ∀ s : ℤ, k = Pi.single (a + 2) s → (k a : ℂ) = 0 := fun s h => by
      rw [h, Pi.single_eq_of_ne (n2 a)]; simp
    have z1 : ∀ s : ℤ, k = Pi.single (a + 1) s → (k a : ℂ) = 0 := fun s h => by
      rw [h, Pi.single_eq_of_ne (n1 a)]; simp
    unfold eig
    split_ifs with h1 h2 h3
    · rw [z2 _ h1, zero_mul]
    · rw [z2 _ h2, zero_mul]
    · rcases h3 with h3 | h3 <;> rw [z1 _ h3, zero_mul]
    · rw [mul_zero]
  real k a := by
    have neg1 : ∀ j : Fin 3, (-k = Pi.single j 1) = (k = Pi.single j (-1)) := fun j => by
      rw [neg_eq_iff_eq_neg, ← Pi.single_neg]
    have neg2 : ∀ j : Fin 3, (-k = Pi.single j (-1)) = (k = Pi.single j 1) := fun j => by
      rw [neg_eq_iff_eq_neg, ← Pi.single_neg, neg_neg]
    unfold eig
    simp only [neg1, neg2]
    by_cases h1 : k = Pi.single (a + 2) 1
    · have h2 : k ≠ Pi.single (a + 2) (-1) := by rw [h1]; exact ne_sign _
      rw [if_neg h2, if_pos h1, if_pos h1]
      simp [Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    by_cases h2 : k = Pi.single (a + 2) (-1)
    · rw [if_pos h2, if_neg h1, if_pos h2]
      simp [Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]
    simp only [or_comm (a := k = Pi.single (a + 1) (-1))]
    split_ifs
    · rw [Complex.star_def, Complex.conj_ofReal]
    · rw [star_zero]
  mean := by
    funext a
    have z : ∀ (j : Fin 3) (s : ℤ), s ≠ 0 → (0 : Mode) ≠ Pi.single j s := fun j s hs h => by
      have := congrFun h j
      rw [Pi.single_eq_same] at this
      exact hs this.symm
    unfold eig
    rw [if_neg (z _ _ (by norm_num)), if_neg (z _ _ (by norm_num)),
      if_neg (not_or.2 ⟨z _ _ (by norm_num), z _ _ (by norm_num)⟩)]
    rfl

lemma mm_pos (i j : Fin 3) (b : Bool) : (mm (i, b) = Pi.single j 1) = (i = j ∧ b = true) := by
  apply propext; revert i j b; decide

lemma mm_neg (i j : Fin 3) (b : Bool) : (mm (i, b) = Pi.single j (-1)) = (i = j ∧ b = false) := by
  apply propext; revert i j b; decide

def sg (b : Bool) : ℂ := if b then 1 else -1

lemma eig_mm (B : ℝ) (i a : Fin 3) (b : Bool) : eig B (mm (i, b)) a
    = if a = i + 1 then -(Complex.I * sg b) * ((B / 2 : ℝ) : ℂ)
      else if a = i + 2 then ((B / 2 : ℝ) : ℂ) else 0 := by
  unfold eig sg
  simp only [mm_pos, mm_neg]
  have c1 : ∀ i a : Fin 3, (i = a + 2) = (a = i + 1) := fun i a => by
    apply propext; revert i a; decide
  have c2 : ∀ i a : Fin 3, (i = a + 1) = (a = i + 2) := fun i a => by
    apply propext; revert i a; decide
  simp only [c1 i a, c2 i a]
  by_cases h1 : a = i + 1
  · have h2 : a ≠ i + 2 := by
      have n : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
      rw [h1]; exact n i
    cases b <;> simp [h1, h2]
  · cases b <;> simp [h1]

lemma modeE_mm (B : ℝ) (i : Fin 3) (b : Bool) : modeE (eig B) (mm (i, b)) = B ^ 2 / 2 := by
  have n : ‖((B / 2 : ℝ) : ℂ)‖ ^ 2 = B ^ 2 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  have s : ‖-(Complex.I * sg b) * ((B / 2 : ℝ) : ℂ)‖ ^ 2 = B ^ 2 / 4 := by
    have u : ‖sg b‖ = 1 := by unfold sg; cases b <;> simp
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, u, one_mul, one_mul, n]
  unfold modeE
  rw [Fin.sum_univ_three]
  have h : ∀ a : Fin 3, ‖eig B (mm (i, b)) a‖ ^ 2
      = if a = i + 1 then B ^ 2 / 4 else if a = i + 2 then B ^ 2 / 4 else 0 := fun a => by
    rw [eig_mm]; split_ifs
    · exact s
    · exact n
    · simp
  rw [h 0, h 1, h 2]
  fin_cases i <;> simp (config := { decide := true }) <;> ring

lemma waveSq_mm (x : Fin 3 × Bool) : waveSq (mm x) = 4 * π ^ 2 := by
  unfold waveSq; rw [modeSq_mm, mul_one]

lemma modeE_eig_out {B : ℝ} {k : Mode} (h : k ∉ Jacobs.Geometry.Cyclic.six) : modeE (eig B) k = 0 := by
  unfold modeE; rw [eig_out h]; simp

lemma gradSq_eig (B : ℝ) : gradSq (eig B) = 12 * π ^ 2 * B ^ 2 := by
  unfold gradSq
  rw [tsum_six _ (fun k h => by rw [modeE_eig_out h, mul_zero])]
  have e : ∀ x : Fin 3 × Bool, waveSq (mm x) * modeE (eig B) (mm x) = 2 * π ^ 2 * B ^ 2 := fun x => by
    obtain ⟨i, b⟩ := x
    rw [waveSq_mm, modeE_mm]; ring
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast; ring

lemma lapSq_eig (B : ℝ) : lapSq (eig B) = 48 * π ^ 4 * B ^ 2 := by
  unfold lapSq
  rw [tsum_six _ (fun k h => by rw [modeE_eig_out h, mul_zero])]
  have e : ∀ x : Fin 3 × Bool, waveSq (mm x) ^ 2 * modeE (eig B) (mm x) = 8 * π ^ 4 * B ^ 2 := fun x => by
    obtain ⟨i, b⟩ := x
    rw [waveSq_mm, modeE_mm]; ring
  simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast; ring

lemma heat_eig (ν B t : ℝ) : heat ν t (eig B) = eig (Real.exp (-(4 * π ^ 2 * ν * t)) * B) := by
  funext k a
  unfold heat
  rw [eig_smul]
  by_cases h : k ∈ Jacobs.Geometry.Cyclic.six
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
    unfold heatMult
    rw [waveSq_mm, show -(ν * (4 * π ^ 2) * t) = -(4 * π ^ 2 * ν * t) by ring]
  · rw [eig_out h]; simp

lemma pr_self (K : C3) : pr K K = 0 := by
  unfold Jacobs.Geometry.Pair.pr
  by_cases h : K = 0
  · simp [h]
  have n : ((‖K‖ : ℝ) : ℂ) ^ 2 ≠ 0 := by
    have : ‖K‖ ≠ 0 := norm_ne_zero_iff.2 h
    exact pow_ne_zero 2 (by exact_mod_cast this)
  have e : ⟪K, K⟫ = ((‖K‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K _
  rw [e, div_self n, one_smul, sub_self]

lemma pair_grad (B : ℝ) (i j : Fin 3) (b b' : Bool) :
    pr (kv (mm (i, b) + mm (j, b'))) (pairv (kv (mm (i, b) + mm (j, b')))
      (vE (eig B (mm (i, b)))) (vE (eig B (mm (j, b'))))) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k : Mode, k = mm (i, b) + mm (j, b') := ⟨_, rfl⟩
  rw [← hk]
  have mmv : ∀ (i l : Fin 3) (b : Bool), ((mm (i, b) l : ℤ) : ℂ) = if l = i then sg b else 0 := by
    intro i l b
    unfold mm sg
    rw [Pi.single_apply]
    split_ifs <;> simp
  have kc : ∀ l, ((k l : ℤ) : ℂ) = (if l = i then sg b else 0) + (if l = j then sg b' else 0) := fun l => by
    rw [hk, Pi.add_apply, Int.cast_add, mmv, mmv]
  have par : ∃ c : ℂ, pairv (kv k) (vE (eig B (mm (i, b)))) (vE (eig B (mm (j, b')))) = c • kv k := by
    by_cases h : i = j
    · subst h
      have z : ∀ b0 : Bool, ⟪kv k, vE (eig B (mm (i, b0)))⟫ = 0 := by
        intro b0
        rw [inner_kv]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l = i
        · have n1 : ∀ i : Fin 3, i ≠ i + 1 := by decide
          have n2 : ∀ i : Fin 3, i ≠ i + 2 := by decide
          rw [hl, eig_mm, if_neg (n1 i), if_neg (n2 i), mul_zero]
        · rw [kc, if_neg hl, if_neg hl, add_zero, zero_mul]
      refine ⟨0, ?_⟩
      unfold Jacobs.Geometry.Pair.pairv
      rw [z, z, zero_smul, zero_smul, zero_smul, add_zero]
    refine ⟨∑ l, eig B (mm (i, b)) l * eig B (mm (j, b')) l, ?_⟩
    refine PiLp.ext fun l => ?_
    unfold Jacobs.Geometry.Pair.pairv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vE_apply, kv_apply, inner_kv, kc, eig_mm,
      Fin.sum_univ_three]
    revert h
    fin_cases i <;> fin_cases j <;> intro h <;> first
      | exact absurd rfl h
      | (cases b <;> cases b' <;> fin_cases l <;> simp (config := { decide := true }) [sg] <;>
          (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring))
  obtain ⟨c, hc⟩ := par
  rw [hc, Jacobs.Geometry.Pair.pr_smul, pr_self, smul_zero]

lemma beltrami (B : ℝ) : lerayField (nonlin (eig B)) = 0 := by
  funext k
  show leray k (nonlin (eig B) k) = 0
  by_cases hk : k = 0
  · unfold leray; rw [if_pos hk]
  have D := data_eig B
  have se : Summable (em (eig B)) := summable_of_ne_finset_zero (s := Jacobs.Geometry.Cyclic.six) fun j h => by
    rw [← norm_vE, eig_out h]; exact norm_zero
  have outz : ∀ j ∉ Jacobs.Geometry.Cyclic.six, vE (eig B j) = 0 := fun j h => by rw [eig_out h]; rfl
  have zl : ∀ (K b : C3), pairv K 0 b = 0 := fun K b => by
    unfold Jacobs.Geometry.Pair.pairv; simp
  have zr : ∀ (K a : C3), pairv K a 0 = 0 := fun K a => by
    unfold Jacobs.Geometry.Pair.pairv; simp
  have pz : ∀ K : C3, pr K 0 = 0 := fun K => by unfold Jacobs.Geometry.Pair.pr; simp
  have term : ∀ j, pr (kv k) (pairv (kv k) (vE (eig B j)) (vE (eig B (k - j)))) = 0 := by
    intro j
    by_cases h1 : j ∈ Jacobs.Geometry.Cyclic.six
    swap
    · rw [outz j h1, zl, pz]
    by_cases h2 : k - j ∈ Jacobs.Geometry.Cyclic.six
    swap
    · rw [outz _ h2, zr, pz]
    obtain ⟨⟨i, b⟩, -, e1⟩ := Finset.mem_image.1 h1
    obtain ⟨⟨i', b'⟩, -, e2⟩ := Finset.mem_image.1 h2
    have ek : k = mm (i, b) + mm (i', b') := by rw [e1, e2]; abel
    rw [← e2, ← e1, ek]
    exact pair_grad B i i' b b'
  have sP : Summable fun j => pairv (kv k) (vE (eig B j)) (vE (eig B (k - j))) :=
    summable_of_ne_finset_zero (s := Jacobs.Geometry.Cyclic.six) fun j h => by rw [outz j h, zl]
  have h0 : pr (kv k) (vE (nonlin (eig B) k)) = 0 := by
    rw [nonlin_pairs D.div se, Jacobs.Geometry.Pair.pr_smul]
    have m := (Jacobs.Geometry.Pair.prL (kv k)).map_tsum sP
    simp only [Jacobs.Geometry.Pair.prL_apply] at m
    rw [m, tsum_congr term, tsum_zero, smul_zero]
  rw [pr_kv hk] at h0
  funext a
  have := congrArg (fun z : C3 => z a) h0
  simpa using this

theorem eig_mild (ν T A : ℝ) : MildSolution 2 ν T (eig A) (fun t => heat ν t (eig A)) := by
  have D := data_eig A
  refine ⟨?_, fun t _ => ?_, fun t _ ε hε => ?_, fun t _ k => ?_⟩
  · funext k a; simp [heat, heatMult]
  · show InHs 2 (heat ν t (eig A))
    rw [heat_eig]; exact (data_eig _).smooth 2
  · obtain ⟨M, hM⟩ : ∃ M : ℝ, M = hsNormSq 2 (eig 1) := ⟨_, rfl⟩
    have scale : ∀ c : ℝ, hsNormSq 2 (eig c) = c ^ 2 * M := by
      intro c
      rw [hM]
      unfold hsNormSq hsNormSqS
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have e : eig c k a = (c : ℂ) * eig 1 k a := by
        rw [← eig_smul, mul_one]
      show weight 2 k ^ 2 * ‖eig c k a‖ ^ 2 = c ^ 2 * (weight 2 k ^ 2 * ‖eig 1 k a‖ ^ 2)
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun t' => (Real.exp (-(4 * π ^ 2 * ν * t')) * A
        - Real.exp (-(4 * π ^ 2 * ν * t)) * A) ^ 2 * M := ⟨_, rfl⟩
    have c : Continuous φ := by rw [hφ]; fun_prop
    have z : φ t = 0 := by rw [hφ]; simp
    obtain ⟨δ, δ0, h⟩ := Metric.continuousAt_iff.1 c.continuousAt ε hε
    refine ⟨δ, δ0, fun t' _ ht' => ?_⟩
    have d := h (show dist t' t < δ by rwa [Real.dist_eq])
    rw [z, Real.dist_eq, sub_zero] at d
    show hsNormSq 2 (heat ν t' (eig A) - heat ν t (eig A)) < ε
    rw [heat_eig, heat_eig, eig_sub, scale]
    rw [hφ] at d
    exact (le_abs_self _).trans_lt d
  · have z : ∀ τ : ℝ, lerayField (nonlin (heat ν τ (eig A))) = 0 := fun τ => by
      rw [heat_eig]; exact beltrami _
    have i : (∫ τ in (0:ℝ)..t, ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (heat ν τ (eig A)))) k a) : Vec)) = 0 := by
      have e : (fun τ => ((fun a => (heatMult ν (t - τ) k : ℂ) * (lerayField (nonlin (heat ν τ (eig A)))) k a) : Vec))
          = fun _ => (0 : Vec) := by
        funext τ a; rw [z]; simp
      rw [e, intervalIntegral.integral_zero]
    rw [i, sub_zero]
    rfl

theorem eig_radius {ν A : ℝ} {u₀ : Field} (hν : 0 < ν) (D : Data u₀)
    (small : gradSq (u₀ - eig A) * Real.exp (3 * (A / ν) ^ 2 + 243 / 8 * (A / ν) ^ 4) < π ^ 2 * ν ^ 2) :
    ∃ u : ℝ → Field, (∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T u₀ u)
      ∧ ∀ t : ℝ, 0 ≤ t → gradSq (u t) ≤ 2 * (12 * π ^ 2 * A ^ 2) + 2 * (π ^ 2 * ν ^ 2) := by
  refine Jacobs.Geometry.Near.near_global_int hν D (data_eig A) (U := fun t => heat ν t (eig A))
    (fun T _ => eig_mild ν T A) (fun s hs => ?_) (fun s hs => ?_) small
  · have val : ∀ r : ℝ, Jacobs.Geometry.Near.cf ν (heat ν r (eig A))
        = 24 * π ^ 2 * A ^ 2 / ν * Real.exp (-(8 * π ^ 2 * ν * r))
          + 486 * π ^ 2 * A ^ 4 / ν ^ 3 * Real.exp (-(16 * π ^ 2 * ν * r)) := by
      intro r
      unfold Jacobs.Geometry.Near.cf
      rw [heat_eig, lapSq_eig, gradSq_eig]
      have e2 : Real.exp (-(8 * π ^ 2 * ν * r)) = Real.exp (-(4 * π ^ 2 * ν * r)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e4 : Real.exp (-(16 * π ^ 2 * ν * r)) = Real.exp (-(4 * π ^ 2 * ν * r)) ^ 4 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [e2, e4]
      have : π ≠ 0 := Real.pi_ne_zero
      have : ν ≠ 0 := hν.ne'
      field_simp
      ring
    have int : ∀ c : ℝ, 0 < c → ∫ r in (0:ℝ)..s, Real.exp (-(c * r)) ≤ 1 / c := by
      intro c c0
      have d : ∀ x ∈ uIcc (0:ℝ) s, HasDerivAt (fun x => -Real.exp (-(c * x)) / c) (Real.exp (-(c * x))) x := by
        intro x _
        have h1 : HasDerivAt (fun x : ℝ => -(c * x)) (-c) x := by
          simpa only [neg_mul, mul_one] using (hasDerivAt_id' x).const_mul (-c)
        refine (h1.exp.neg.div_const c).congr_deriv ?_
        have := c0.ne'
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by fun_prop) _ _)]
      rw [mul_zero, neg_zero, Real.exp_zero, ← sub_div]
      refine div_le_div_of_nonneg_right ?_ c0.le
      have := Real.exp_pos (-(c * s))
      linarith
    have c1 : (0:ℝ) < 8 * π ^ 2 * ν := by positivity
    have c2 : (0:ℝ) < 16 * π ^ 2 * ν := by positivity
    have i1 := int _ c1
    have i2 := int _ c2
    rw [intervalIntegral.integral_congr (g := fun r => 24 * π ^ 2 * A ^ 2 / ν * Real.exp (-(8 * π ^ 2 * ν * r))
      + 486 * π ^ 2 * A ^ 4 / ν ^ 3 * Real.exp (-(16 * π ^ 2 * ν * r))) (fun r _ => val r),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have m1 := mul_le_mul_of_nonneg_left i1 (by positivity : (0:ℝ) ≤ 24 * π ^ 2 * A ^ 2 / ν)
    have m2 := mul_le_mul_of_nonneg_left i2 (by positivity : (0:ℝ) ≤ 486 * π ^ 2 * A ^ 4 / ν ^ 3)
    have e : 24 * π ^ 2 * A ^ 2 / ν * (1 / (8 * π ^ 2 * ν))
        + 486 * π ^ 2 * A ^ 4 / ν ^ 3 * (1 / (16 * π ^ 2 * ν))
        = 3 * (A / ν) ^ 2 + 243 / 8 * (A / ν) ^ 4 := by
      have : π ≠ 0 := Real.pi_ne_zero
      have : ν ≠ 0 := hν.ne'
      field_simp
      ring
    linarith
  · show gradSq (heat ν s (eig A)) ≤ _
    rw [heat_eig, gradSq_eig, mul_pow]
    have le : Real.exp (-(4 * π ^ 2 * ν * s)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ 4 * π ^ 2 * ν * s := by positivity
      linarith)
    have e1 : Real.exp (-(4 * π ^ 2 * ν * s)) ^ 2 ≤ 1 := pow_le_one₀ (Real.exp_pos _).le le
    have := mul_le_mul_of_nonneg_right e1 (sq_nonneg A)
    have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 12 * π ^ 2)
    linarith

theorem eig_solTorus {ν A : ℝ} {u₀ : Field} (hν : 0 < ν) (D : Data u₀)
    (small : gradSq (u₀ - eig A) * Real.exp (3 * (A / ν) ^ 2 + 243 / 8 * (A / ν) ^ 4) < π ^ 2 * ν ^ 2) :
    Clay.NavierStokes.SolTorus ν (synth u₀) Clay.NavierStokes.zeroForce := by
  obtain ⟨u, hu, -⟩ := eig_radius hν D small
  exact Jacobs.Geometry.Middle.solTorus_synth_of_global hν D ⟨u, hu⟩

theorem synth_eig (A : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    synth (eig A) x a = A * (Real.sin (2 * π * x (a + 2)) + Real.cos (2 * π * x (a + 1))) := by
  obtain ⟨p, hp⟩ : ∃ p : Mode, p = Pi.single (a + 2) 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Mode, q = Pi.single (a + 2) (-1) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Mode, r = Pi.single (a + 1) 1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Mode, w = Pi.single (a + 1) (-1) := ⟨_, rfl⟩
  have diff : ∀ (i j : Fin 3) (s t : ℤ), i ≠ j → s ≠ 0 → (Pi.single i s : Mode) ≠ Pi.single j t := by
    intro i j s t ij s0 h
    have := congrFun h i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne ij] at this
    exact s0 this
  have n21 : a + 2 ≠ a + 1 := by
    have n : ∀ a : Fin 3, a + 2 ≠ a + 1 := by decide
    exact n a
  have pq : p ≠ q := by rw [hp, hq]; exact ne_sign _
  have rw' : r ≠ w := by rw [hr, hw]; exact ne_sign _
  have pr' : p ≠ r := by rw [hp, hr]; exact diff _ _ _ _ n21 (by norm_num)
  have pw : p ≠ w := by rw [hp, hw]; exact diff _ _ _ _ n21 (by norm_num)
  have qr : q ≠ r := by rw [hq, hr]; exact diff _ _ _ _ n21 (by norm_num)
  have qw : q ≠ w := by rw [hq, hw]; exact diff _ _ _ _ n21 (by norm_num)
  have out : ∀ k ∉ ({p, q, r, w} : Finset Mode), eig A k a
      * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨h1, h2, h3, h4⟩ := hk
    have : eig A k a = 0 := by
      unfold eig
      rw [if_neg (by rwa [← hp]), if_neg (by rwa [← hq]), if_neg (not_or.2 ⟨by rwa [← hr], by rwa [← hw]⟩)]
    rw [this, zero_mul]
  have ph : ∀ (j : Fin 3) (s : ℤ), ∑ i, ((Pi.single j s : Mode) i : ℂ) * (x i : ℂ) = (s : ℂ) * (x j : ℂ) := by
    intro j s
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro i _ h; rw [Pi.single_eq_of_ne h]; simp
    · simp
  have vp : eig A p a = -(Complex.I) * ((A / 2 : ℝ) : ℂ) := by unfold eig; rw [if_pos (by rw [hp])]
  have vq : eig A q a = Complex.I * ((A / 2 : ℝ) : ℂ) := by
    unfold eig; rw [if_neg (by rw [← hp]; exact pq.symm), if_pos (by rw [hq])]
  have vr : eig A r a = ((A / 2 : ℝ) : ℂ) := by
    unfold eig
    rw [if_neg (by rw [← hp]; exact pr'.symm), if_neg (by rw [← hq]; exact qr.symm), if_pos (Or.inl hr)]
  have vw : eig A w a = ((A / 2 : ℝ) : ℂ) := by
    unfold eig
    rw [if_neg (by rw [← hp]; exact pw.symm), if_neg (by rw [← hq]; exact qw.symm), if_pos (Or.inr hw)]
  show (∑' k : Mode, eig A k a * Complex.exp (2 * π * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ))).re = _
  rw [tsum_eq_sum out]
  rw [Finset.sum_insert (by simp [pq, pr', pw]), Finset.sum_insert (by simp [qr, qw]), Finset.sum_pair rw']
  rw [vp, vq, vr, vw, hp, hq, hr, hw, ph, ph, ph, ph]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * π * x (a + 2) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = 2 * π * x (a + 1) := ⟨_, rfl⟩
  have e1 : (2 * π * Complex.I * (((1:ℤ) : ℂ) * (x (a + 2) : ℂ))) = (θ : ℂ) * Complex.I := by
    rw [hθ]; push_cast; ring
  have e2 : (2 * π * Complex.I * (((-1:ℤ) : ℂ) * (x (a + 2) : ℂ))) = -(θ : ℂ) * Complex.I := by
    rw [hθ]; push_cast; ring
  have e3 : (2 * π * Complex.I * (((1:ℤ) : ℂ) * (x (a + 1) : ℂ))) = (φ : ℂ) * Complex.I := by
    rw [hφ]; push_cast; ring
  have e4 : (2 * π * Complex.I * (((-1:ℤ) : ℂ) * (x (a + 1) : ℂ))) = -(φ : ℂ) * Complex.I := by
    rw [hφ]; push_cast; ring
  rw [e1, e2, e3, e4, ← hθ, ← hφ]
  have key : -Complex.I * ((A / 2 : ℝ) : ℂ) * Complex.exp ((θ:ℂ) * Complex.I)
      + (Complex.I * ((A / 2 : ℝ) : ℂ) * Complex.exp (-(θ:ℂ) * Complex.I)
      + (((A / 2 : ℝ) : ℂ) * Complex.exp ((φ:ℂ) * Complex.I) + ((A / 2 : ℝ) : ℂ) * Complex.exp (-(φ:ℂ) * Complex.I)))
      = ((A * (Real.sin θ + Real.cos φ) : ℝ) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.cos_neg, Complex.sin_neg]
    push_cast
    linear_combination (-(A:ℂ) * Complex.sin θ) * Complex.I_sq
  rw [key]
  exact Complex.ofReal_re _

lemma grad_six {f : Field} (sf : Summable fun k => waveSq k * modeE f k) (m : ℝ) (S : Finset (Fin 3 × Bool))
    (h : ∀ x ∈ S, m ≤ modeE f (mm x)) : (S.card : ℝ) * (4 * π ^ 2 * m) ≤ gradSq f := by
  have l := sf.sum_le_tsum (S.image mm) fun k _ => mul_nonneg (waveSq_nn k)
    (Finset.sum_nonneg fun a _ => sq_nonneg _)
  rw [Finset.sum_image fun a _ b _ e => mm_inj e] at l
  unfold gradSq
  refine le_trans ?_ l
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [waveSq_mm]
  exact mul_le_mul_of_nonneg_left (h x hx) (by positivity)

lemma grad_sub_summable {u a : Field} (Du : Data u) (Da : Data a) :
    Summable fun k => waveSq k * modeE (u - a) k := by
  have s1 := Jacobs.Geometry.Agmon.summable_grad (Du.smooth 2)
  have s2 := Jacobs.Geometry.Agmon.summable_grad (Da.smooth 2)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (waveSq_nn k) (Finset.sum_nonneg fun a _ => sq_nonneg _))
    (fun k => ?_) ((s1.add s2).mul_left 2)
  have h : modeE (u - a) k ≤ 2 * (modeE u k + modeE a k) := by
    unfold modeE
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have t : ‖u k i - a k i‖ ≤ ‖u k i‖ + ‖a k i‖ := norm_sub_le _ _
    have s := pow_le_pow_left₀ (norm_nonneg _) t 2
    show ‖u k i - a k i‖ ^ 2 ≤ _
    nlinarith [sq_nonneg (‖u k i‖ - ‖a k i‖)]
  have := mul_le_mul_of_nonneg_left h (waveSq_nn k)
  linarith

theorem dist_missing_axis (A : ℝ) {a : Field} (Da : Data a) (j : Fin 3) (h : ∀ b : Bool, a (mm (j, b)) = 0) :
    2 * π ^ 2 * A ^ 2 ≤ gradSq (uA A - a) := by
  have l := grad_six (grad_sub_summable (data A) Da) (A ^ 2 / 4) {(j, true), (j, false)} (fun x hx => by
    have e : modeE (uA A - a) (mm x) = modeE (uA A) (mm x) := by
      have z : a (mm x) = 0 := by
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact h true
        · exact h false
      unfold modeE
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.sub_apply, Pi.sub_apply, z, Pi.zero_apply, sub_zero]
    rw [e, ← Jacobs.Geometry.HighSelf.em_sq, em_mm, div_pow, sq_abs]; norm_num)
  have c : ({(j, true), (j, false)} : Finset (Fin 3 × Bool)).card = 2 := by
    rw [Finset.card_pair]; simp
  rw [c] at l
  push_cast at l
  linarith

def CurlEigen (lam : ℝ) (a : Field) : Prop := ∀ (k : Mode) (c : Fin 3),
  2 * π * Complex.I * ((k (c + 1) : ℂ) * a k (c + 2) - (k (c + 2) : ℂ) * a k (c + 1)) = (lam : ℂ) * a k c

theorem dist_curl (A lam : ℝ) {a : Field} (Da : Data a) (h : CurlEigen lam a) :
    3 * π ^ 2 * A ^ 2 ≤ gradSq (uA A - a) := by
  have each : ∀ x ∈ (Finset.univ : Finset (Fin 3 × Bool)), A ^ 2 / 8 ≤ modeE (uA A - a) (mm x) := by
    rintro ⟨i, b⟩ -
    obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, σ = if b then 1 else -1 := ⟨_, rfl⟩
    have σn : ‖(σ : ℂ)‖ = 1 := by rw [hσ]; cases b <;> simp
    have σa : |(σ : ℝ)| = 1 := by rw [hσ]; cases b <;> simp
    have ks : ∀ l, mm (i, b) l = if l = i then σ else 0 := fun l => by
      unfold mm; rw [hσ, Pi.single_apply]
    have c1 : ∀ i : Fin 3, i + 1 + 1 = i + 2 := by decide
    have c2 : ∀ i : Fin 3, i + 1 + 2 = i := by decide
    have c3 : ∀ i : Fin 3, i + 2 + 1 = i := by decide
    have c4 : ∀ i : Fin 3, i + 2 + 2 = i + 1 := by decide
    have n1 : ∀ i : Fin 3, i + 1 ≠ i := by decide
    have n2 : ∀ i : Fin 3, i + 2 ≠ i := by decide
    obtain ⟨p, hp⟩ : ∃ p, p = a (mm (i, b)) (i + 1) := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = a (mm (i, b)) (i + 2) := ⟨_, rfl⟩
    have e1 := h (mm (i, b)) (i + 1)
    have e2 := h (mm (i, b)) (i + 2)
    rw [c1, c2, ks, ks, if_neg (n2 i), if_pos rfl, ← hp, ← hq] at e1
    rw [c3, c4, ks, ks, if_pos rfl, if_neg (n1 i), ← hp, ← hq] at e2
    push_cast at e1 e2
    rw [zero_mul, zero_sub] at e1
    rw [zero_mul, sub_zero] at e2
    have m1 : 2 * π * ‖q‖ = |lam| * ‖p‖ := by
      have := congrArg (fun z : ℂ => ‖z‖) e1
      simpa [norm_mul, norm_neg, σn, σa, abs_of_pos Real.pi_pos] using this
    have m2 : 2 * π * ‖p‖ = |lam| * ‖q‖ := by
      have := congrArg (fun z : ℂ => ‖z‖) e2
      simpa [norm_mul, σn, σa, abs_of_pos Real.pi_pos] using this
    have low : ‖((A / 2 : ℝ) : ℂ) - p‖ ^ 2 + ‖q‖ ^ 2 ≤ modeE (uA A - a) (mm (i, b)) := by
      have v : ∀ l, (uA A - a) (mm (i, b)) l = (if l = i + 1 then ((A / 2 : ℝ) : ℂ) else 0) - a (mm (i, b)) l := by
        intro l
        rw [Pi.sub_apply, Pi.sub_apply]
        congr 1
        unfold uA
        simp only [mm_iff]
      have n12 : ∀ i : Fin 3, i + 2 ≠ i + 1 := by decide
      have two : ({i + 1, i + 2} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
      have l := Finset.sum_le_sum_of_subset_of_nonneg two
        (f := fun l => ‖(uA A - a) (mm (i, b)) l‖ ^ 2) (fun _ _ _ => sq_nonneg _)
      rw [Finset.sum_pair (n12 i).symm] at l
      unfold modeE
      refine le_trans (le_of_eq ?_) l
      rw [v, v, if_pos rfl, if_neg (n12 i), ← hp, ← hq, zero_sub, norm_neg]
    refine le_trans ?_ low
    have half : ‖((A / 2 : ℝ) : ℂ)‖ = |A| / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    have qp : p = 0 ∨ ‖q‖ = ‖p‖ := by
      by_cases hp0 : p = 0
      · exact Or.inl hp0
      right
      have pp : 0 < ‖p‖ := norm_pos_iff.2 hp0
      have s : (2 * π) ^ 2 * ‖p‖ = |lam| ^ 2 * ‖p‖ := by
        have : (2 * π) * (2 * π * ‖p‖) = |lam| * (2 * π * ‖q‖) := by rw [m2]; ring
        rw [m1] at this
        nlinarith
      have l2 : |lam| = 2 * π := by
        have := mul_right_cancel₀ pp.ne' s
        exact ((pow_left_inj₀ (by positivity) (abs_nonneg _) two_ne_zero).1 this).symm
      rw [l2] at m1
      exact mul_left_cancel₀ (by positivity : (2:ℝ) * π ≠ 0) m1
    rcases qp with z | z
    · rw [z, sub_zero, half, div_pow, sq_abs]
      nlinarith [sq_nonneg ‖q‖, sq_nonneg A]
    · rw [z]
      have t : |A| / 2 ≤ ‖((A / 2 : ℝ) : ℂ) - p‖ + ‖p‖ := by
        rw [← half]
        have := norm_add_le (((A / 2 : ℝ) : ℂ) - p) p
        rwa [sub_add_cancel] at this
      have s := pow_le_pow_left₀ (by positivity) t 2
      rw [div_pow, sq_abs] at s
      nlinarith [sq_nonneg (‖((A / 2 : ℝ) : ℂ) - p‖ - ‖p‖)]
  have l := grad_six (grad_sub_summable (data A) Da) (A ^ 2 / 8) Finset.univ each
  have c : (Finset.univ : Finset (Fin 3 × Bool)).card = 6 := by simp
  rw [c] at l
  push_cast at l
  linarith

lemma data_scale (c : ℝ) {f : Field} (D : Data f) : Data (OpenObligations.Torus.Scaling.fscale c f) where
  smooth r i := by
    have h := (D.smooth r i).mul_left (|c| ^ 2)
    refine h.congr fun k => ?_
    show _ = weight r k ^ 2 * ‖(c : ℂ) * f k i‖ ^ 2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]; ring
  div k := by
    have h := D.div k
    have e : ∑ i, (k i : ℂ) * OpenObligations.Torus.Scaling.fscale c f k i = (c : ℂ) * ∑ i, (k i : ℂ) * f k i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold OpenObligations.Torus.Scaling.fscale; ring
    rw [e, h, mul_zero]
  real k i := by
    unfold OpenObligations.Torus.Scaling.fscale
    rw [D.real k i, star_mul', Complex.star_def, Complex.conj_ofReal]
  mean := by
    funext a
    unfold OpenObligations.Torus.Scaling.fscale
    rw [D.mean]; simp

theorem plane_solTorus {ν : ℝ} (hν : 0 < ν) {n : Mode} {u₀ a : Field} (Da : Data a) (n0 : n ≠ 0)
    (pa : Jacobs.Geometry.Selection.OnPlane n a) (D : Data u₀)
    (small : gradSq (OpenObligations.Torus.Scaling.fscale ν⁻¹ u₀ - OpenObligations.Torus.Scaling.fscale ν⁻¹ a)
      * Real.exp (Jacobs.Geometry.Selection.kappa (OpenObligations.Torus.Scaling.fscale ν⁻¹ a)) < π ^ 2) :
    Clay.NavierStokes.SolTorus ν (synth u₀) Clay.NavierStokes.zeroForce := by
  have pa' : Jacobs.Geometry.Selection.OnPlane n (OpenObligations.Torus.Scaling.fscale ν⁻¹ a) := by
    intro k hk
    funext i
    unfold OpenObligations.Torus.Scaling.fscale
    rw [pa k hk]; simp
  obtain ⟨w, hw, -⟩ := Jacobs.Geometry.Selection.plane_neighbourhood (data_scale ν⁻¹ Da) n0 pa'
    (data_scale ν⁻¹ D) small
  refine Jacobs.Geometry.Middle.solTorus_synth_of_global hν D
    ⟨fun t => OpenObligations.Torus.Scaling.fscale ν (w (ν * t)), fun T hT => ?_⟩
  have s := OpenObligations.Torus.Scaling.mild_scale_up 2 ν T hν hT (OpenObligations.Torus.Scaling.fscale ν⁻¹ u₀) w
    (hw (ν * T) (mul_nonneg hν.le hT))
  have e : OpenObligations.Torus.Scaling.fscale ν (OpenObligations.Torus.Scaling.fscale ν⁻¹ u₀) = u₀ := by
    funext k i
    unfold OpenObligations.Torus.Scaling.fscale
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hν.ne', Complex.ofReal_one, one_mul]
  rwa [e] at s

#print axioms eig_mild
#print axioms eig_radius
#print axioms eig_solTorus
#print axioms synth_eig
#print axioms dist_missing_axis
#print axioms dist_curl
#print axioms plane_solTorus

end Jacobs.Geometry.Eigen
