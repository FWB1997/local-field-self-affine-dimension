module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace LocalFieldSelfAffine

/-- Determinant of a 2x2 upper-triangular matrix over any commutative ring. -/
theorem det_upper_triangular_two {R : Type*} [CommRing R] (lam_fib β lam_proj : R) :
    Matrix.det !![lam_fib, β; 0, lam_proj] = lam_fib * lam_proj := by
  simp [Matrix.det_fin_two_of]

/-- Ultrametric upper-triangular strip inclusion:
    Algebraic core of Theorem A Step A4 (`Π(S_{m,N}) ⊆ B(Π(ω), q_K^{-N})`). -/
theorem upper_triangular_ball_inclusion {K : Type*} [NormedField K] [IsUltrametricDist K]
    {lam_fib β lam_proj z₁ z₂ : K} {r_N r_D1 r_a1 r_d : ℝ}
    (hlam_fib : ‖lam_fib‖ ≤ r_N) (hlam_proj : ‖lam_proj‖ ≤ r_D1) (hβ : ‖β‖ ≤ r_a1)
    (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ r_d)
    (ha1d : r_a1 * r_d ≤ r_N) (hD1d : r_D1 * r_d ≤ r_N) :
    max ‖lam_fib * z₁ + β * z₂‖ ‖lam_proj * z₂‖ ≤ r_N := by
  have hr_N : 0 ≤ r_N := (norm_nonneg lam_fib).trans hlam_fib
  have hr_a1 : 0 ≤ r_a1 := (norm_nonneg β).trans hβ
  have hr_D1 : 0 ≤ r_D1 := (norm_nonneg lam_proj).trans hlam_proj
  have h1 : ‖lam_fib * z₁‖ ≤ r_N := by
    rw [norm_mul]
    calc ‖lam_fib‖ * ‖z₁‖ ≤ r_N * 1 := mul_le_mul hlam_fib hz₁ (norm_nonneg z₁) hr_N
      _ = r_N := mul_one r_N
  have h2 : ‖β * z₂‖ ≤ r_N := by
    rw [norm_mul]
    calc ‖β‖ * ‖z₂‖ ≤ r_a1 * r_d := mul_le_mul hβ hz₂ (norm_nonneg z₂) hr_a1
      _ ≤ r_N := ha1d
  have h3 : ‖lam_proj * z₂‖ ≤ r_N := by
    rw [norm_mul]
    calc ‖lam_proj‖ * ‖z₂‖ ≤ r_D1 * r_d := mul_le_mul hlam_proj hz₂ (norm_nonneg z₂) hr_D1
      _ ≤ r_N := hD1d
  have h12 : ‖lam_fib * z₁ + β * z₂‖ ≤ r_N :=
    le_trans (IsUltrametricDist.norm_add_le_max (lam_fib * z₁) (β * z₂)) (max_le h1 h2)
  exact max_le h12 h3

/-- Finite-partition Radon-Nikodym expectation bound `E[P([u]|F) / P([u]|G)] ≤ 1`
    for a partition `G` (indexed by `β`) refining `F` (indexed by `α` via `π : β → α`).
    Used in both Theorem A Step A4 and Step P1(2). -/
theorem discrete_radon_nikodym_expectation_le_one
    {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α]
    (π : β → α) (w : ι → β → ℝ)
    (hw_nonneg : ∀ u b, 0 ≤ w u b)
    (hw_sum : ∑ u : ι, ∑ b : β, w u b = 1) :
    let P_F : ι → α → ℝ := fun u a =>
      (∑ b ∈ Finset.univ.filter (fun b => π b = a), w u b) /
        (∑ u' : ι, ∑ b ∈ Finset.univ.filter (fun b => π b = a), w u' b)
    let P_G : ι → β → ℝ := fun u b =>
      w u b / (∑ u' : ι, w u' b)
    ∑ u : ι, ∑ b : β, w u b * (P_F u (π b) / P_G u b) ≤ 1 := by
  intro P_F P_G
  let w_G : β → ℝ := fun b => ∑ u' : ι, w u' b
  have hw_G_nonneg : ∀ b, 0 ≤ w_G b := fun b =>
    Finset.sum_nonneg fun u' _ => hw_nonneg u' b
  have hP_F_nonneg : ∀ u a, 0 ≤ P_F u a := fun u a => by
    apply div_nonneg
    · exact Finset.sum_nonneg fun b _ => hw_nonneg u b
    · exact Finset.sum_nonneg fun u' _ => Finset.sum_nonneg fun b _ => hw_nonneg u' b
  have hterm : ∀ u b, w u b * (P_F u (π b) / P_G u b) ≤ w_G b * P_F u (π b) := by
    intro u b
    by_cases h0 : w u b = 0
    · rw [h0, zero_mul]
      exact mul_nonneg (hw_G_nonneg b) (hP_F_nonneg u (π b))
    · have hpos : 0 < w u b := lt_of_le_of_ne (hw_nonneg u b) (Ne.symm h0)
      have hwG_pos : 0 < w_G b :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (fun u' _ => hw_nonneg u' b) (Finset.mem_univ u))
      have hwG_ne : w_G b ≠ 0 := ne_of_gt hwG_pos
      change w u b * (P_F u (π b) / (w u b / w_G b)) ≤ w_G b * P_F u (π b)
      have heq : w u b * (P_F u (π b) / (w u b / w_G b)) = w_G b * P_F u (π b) := by
        field_simp [h0, hwG_ne]
      exact le_of_eq heq
  have hP_F_sum : ∀ a : α, ∑ u : ι, P_F u a ≤ 1 := by
    intro a
    change ∑ u : ι,
        (∑ b ∈ Finset.univ.filter (fun b => π b = a), w u b) /
          (∑ u' : ι, ∑ b ∈ Finset.univ.filter (fun b => π b = a), w u' b) ≤ 1
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    set denom := ∑ u' : ι, ∑ b ∈ Finset.univ.filter (fun b => π b = a), w u' b
    by_cases hd : denom = 0
    · rw [hd, div_zero]
      exact zero_le_one
    · rw [div_self hd]
  calc
    ∑ u : ι, ∑ b : β, w u b * (P_F u (π b) / P_G u b)
        ≤ ∑ u : ι, ∑ b : β, w_G b * P_F u (π b) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun b _ => hterm u b
    _ = ∑ b : β, ∑ u : ι, w_G b * P_F u (π b) := Finset.sum_comm
    _ = ∑ b : β, w_G b * ∑ u : ι, P_F u (π b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.mul_sum]
    _ ≤ ∑ b : β, w_G b * 1 :=
          Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hP_F_sum (π b)) (hw_G_nonneg b)
    _ = ∑ b : β, ∑ u : ι, w u b := by simp [w_G]
    _ = ∑ u : ι, ∑ b : β, w u b := Finset.sum_comm
    _ = 1 := hw_sum

/-- Discrete Doob maximal envelope bound (Theorem A Step A2):
    If a stopping time `τ : Ω → Option (Fin (M + 1))` is adapted to a finite filtration
    `f : Fin (M + 1) → Ω → Fin K` and each stopped atom satisfies an `ε`-tail bound on `A`,
    then the total `w`-mass of `A ∩ {τ isSome}` is at most `ε * ∑ x, w x`. -/
theorem discrete_doob_stopping_tail_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {M K : ℕ}
    (f : Fin (M + 1) → Ω → Fin K)
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (A : Finset Ω) (τ : Ω → Option (Fin (M + 1)))
    (ε : ℝ) (hε : 0 ≤ ε)
    (h_adapted : ∀ (n : Fin (M + 1)) (x y : Ω), f n x = f n y → τ x = some n → τ y = some n)
    (h_atom : ∀ (n : Fin (M + 1)) (k : Fin K), (∃ x, τ x = some n ∧ f n x = k) →
      (∑ x ∈ A.filter (fun x => f n x = k), w x) ≤
        ε * (∑ x ∈ Finset.univ.filter (fun x => f n x = k), w x)) :
    (∑ x ∈ A.filter (fun x => (τ x).isSome), w x) ≤ ε * ∑ x : Ω, w x := by
  have hsplit_isSome : ∀ (S : Finset Ω),
      ∑ x ∈ S.filter (fun x => (τ x).isSome), w x =
        ∑ n : Fin (M + 1), ∑ x ∈ S.filter (fun x => τ x = some n), w x := by
    intro S
    have hrhs :
        ∑ n : Fin (M + 1), ∑ x ∈ S.filter (fun x => τ x = some n), w x =
          ∑ x ∈ S, ∑ n : Fin (M + 1), if τ x = some n then w x else 0 := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hrhs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases hτ : τ x with
    | none => simp
    | some m => simp
  have hsplit_fn : ∀ (S : Finset Ω) (n : Fin (M + 1)),
      ∑ x ∈ S.filter (fun x => τ x = some n), w x =
        ∑ k : Fin K, ∑ x ∈ S.filter (fun x => τ x = some n ∧ f n x = k), w x := by
    intro S n
    have hrhs :
        ∑ k : Fin K, ∑ x ∈ S.filter (fun x => τ x = some n ∧ f n x = k), w x =
          ∑ x ∈ S, ∑ k : Fin K, if τ x = some n ∧ f n x = k then w x else 0 := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hrhs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hτ : τ x = some n
    · simp [hτ]
    · simp [hτ]
  have hstep_nk : ∀ (n : Fin (M + 1)) (k : Fin K),
      ∑ x ∈ A.filter (fun x => τ x = some n ∧ f n x = k), w x ≤
        ε * ∑ x ∈ Finset.univ.filter (fun x => τ x = some n ∧ f n x = k), w x := by
    intro n k
    by_cases hne : ∃ x, τ x = some n ∧ f n x = k
    · rcases hne with ⟨x₀, hx₀τ, hx₀f⟩
      have hfiltA : A.filter (fun x => τ x = some n ∧ f n x = k) =
          A.filter (fun x => f n x = k) := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hxA, _, hfx⟩ => ⟨hxA, hfx⟩,
          fun ⟨hxA, hfx⟩ => ⟨hxA, h_adapted n x₀ x (hx₀f.trans hfx.symm) hx₀τ, hfx⟩⟩
      have hfiltU : Finset.univ.filter (fun x => τ x = some n ∧ f n x = k) =
          Finset.univ.filter (fun x => f n x = k) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hfx⟩ => hfx,
          fun hfx => ⟨h_adapted n x₀ x (hx₀f.trans hfx.symm) hx₀τ, hfx⟩⟩
      rw [hfiltA, hfiltU]
      exact h_atom n k ⟨x₀, hx₀τ, hx₀f⟩
    · have hemptyA : A.filter (fun x => τ x = some n ∧ f n x = k) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro ⟨_, hτ, hf⟩
        exact hne ⟨x, hτ, hf⟩
      have hemptyU : Finset.univ.filter (fun x => τ x = some n ∧ f n x = k) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro ⟨hτ, hf⟩
        exact hne ⟨x, hτ, hf⟩
      rw [hemptyA, hemptyU]
      simp
  calc
    ∑ x ∈ A.filter (fun x => (τ x).isSome), w x
        = ∑ n : Fin (M + 1), ∑ x ∈ A.filter (fun x => τ x = some n), w x := hsplit_isSome A
    _ = ∑ n : Fin (M + 1), ∑ k : Fin K,
          ∑ x ∈ A.filter (fun x => τ x = some n ∧ f n x = k), w x := by
          refine Finset.sum_congr rfl fun n _ => hsplit_fn A n
    _ ≤ ∑ n : Fin (M + 1), ∑ k : Fin K,
          ε * ∑ x ∈ Finset.univ.filter (fun x => τ x = some n ∧ f n x = k), w x :=
          Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun k _ => hstep_nk n k
    _ = ε * ∑ n : Fin (M + 1), ∑ k : Fin K,
          ∑ x ∈ Finset.univ.filter (fun x => τ x = some n ∧ f n x = k), w x := by
          simp_rw [← Finset.mul_sum]
    _ = ε * ∑ n : Fin (M + 1), ∑ x ∈ Finset.univ.filter (fun x => τ x = some n), w x := by
          congr 1
          refine Finset.sum_congr rfl fun n _ => (hsplit_fn Finset.univ n).symm
    _ = ε * ∑ x ∈ Finset.univ.filter (fun x => (τ x).isSome), w x := by
          rw [← hsplit_isSome Finset.univ]
    _ ≤ ε * ∑ x : Ω, w x := by
          refine mul_le_mul_of_nonneg_left ?_ hε
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun x _ _ => hw x)

/-- Finite Shannon entropy `H(p) = - ∑ x, p x * log (p x)` (natural logarithm). -/
noncomputable def finite_shannon_entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -∑ x : α, p x * Real.log (p x)

/-- Finite Kullback-Leibler divergence `D_KL(p ‖ q) = ∑ x, p x * log (p x / q x)`. -/
noncomputable def finite_kl_div {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x : α, p x * Real.log (p x / q x)

/-- Finite conditional Shannon entropy `H(X | Y)` for a joint weight table `joint : X → Y → ℝ`. -/
noncomputable def finite_cond_entropy {X Y : Type*} [Fintype X] [Fintype Y]
    (joint : X → Y → ℝ) : ℝ :=
  -∑ y : Y, ∑ x : X, joint x y * Real.log (joint x y / (∑ x' : X, joint x' y))

/-- Gibbs' inequality: `0 ≤ D_KL(p ‖ q)` for finite probability distributions `p, q`
    with `p ≪ q`. -/
theorem kl_div_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hp_sum : ∑ x : α, p x = 1) (hq_sum : ∑ x : α, q x = 1)
    (habs : ∀ x, 0 < p x → 0 < q x) :
    0 ≤ finite_kl_div p q := by
  have hterm : ∀ x : α, p x - q x ≤ p x * Real.log (p x / q x) := by
    intro x
    by_cases h0 : p x = 0
    · rw [h0, zero_mul, zero_sub]
      exact neg_nonpos.mpr (hq_nonneg x)
    · have hp_pos : 0 < p x := lt_of_le_of_ne (hp_nonneg x) (Ne.symm h0)
      have hq_pos : 0 < q x := habs x hp_pos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
      have hlog_neg : Real.log (q x / p x) = -Real.log (p x / q x) := by
        rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hp_pos),
            Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq_pos)]
        ring
      have hrhs : p x * (q x / p x - 1) = q x - p x := by
        field_simp [ne_of_gt hp_pos]
      rw [hlog_neg, hrhs, mul_neg] at hmul
      exact neg_le_neg_iff.mp (by rw [neg_sub]; exact hmul)
  have hsum : ∑ x : α, (p x - q x) ≤ ∑ x : α, p x * Real.log (p x / q x) :=
    Finset.sum_le_sum fun x _ => hterm x
  rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self] at hsum
  exact hsum

/-- Exact Jensen-Shannon entropy-deficit identity:
    `H(∑ u, lam u * p u) - ∑ u, lam u * H(p u) = ∑ u, lam u * D_KL(p u ‖ r)`. -/
theorem jensen_shannon_exact_identity {ι α : Type*} [Fintype ι] [Fintype α]
    (lam : ι → ℝ) (p : ι → α → ℝ)
    (hlam_nonneg : ∀ u, 0 ≤ lam u)
    (hp_nonneg : ∀ u x, 0 ≤ p u x) :
    let r : α → ℝ := fun x => ∑ u : ι, lam u * p u x
    finite_shannon_entropy r - ∑ u : ι, lam u * finite_shannon_entropy (p u) =
      ∑ u : ι, lam u * finite_kl_div (p u) r := by
  intro r
  unfold finite_shannon_entropy finite_kl_div
  have h1 :
      -∑ x : α, r x * Real.log (r x) =
        ∑ u : ι, ∑ x : α, -(lam u * p u x * Real.log (r x)) := by
    rw [← Finset.sum_neg_distrib]
    trans ∑ x : α, ∑ u : ι, -(lam u * p u x * Real.log (r x))
    · refine Finset.sum_congr rfl fun x _ => ?_
      change -((∑ u : ι, lam u * p u x) * Real.log (r x)) = _
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    · exact Finset.sum_comm
  have h2 :
      -(∑ u : ι, lam u * (-∑ x : α, p u x * Real.log (p u x))) =
        ∑ u : ι, ∑ x : α, lam u * p u x * Real.log (p u x) := by
    simp only [mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum, mul_assoc]
  rw [sub_eq_add_neg, h1, h2, ← Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases hlam0 : lam u = 0
  · simp [hlam0]
  · by_cases hp0 : p u x = 0
    · simp [hp0]
    · have hlam_pos : 0 < lam u := lt_of_le_of_ne (hlam_nonneg u) (Ne.symm hlam0)
      have hp_pos : 0 < p u x := lt_of_le_of_ne (hp_nonneg u x) (Ne.symm hp0)
      have hr_pos : 0 < r x := by
        have hterm_pos : 0 < lam u * p u x := mul_pos hlam_pos hp_pos
        exact lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum (fun u' _ => mul_nonneg (hlam_nonneg u') (hp_nonneg u' x))
            (Finset.mem_univ u))
      rw [Real.log_div hp0 (ne_of_gt hr_pos)]
      ring

/-- Chain rule for finite conditional entropy: `H(X | Y) = H(X, Y) - H(Y)`. -/
theorem finite_cond_entropy_eq_sub {X Y : Type*} [Fintype X] [Fintype Y]
    (joint : X → Y → ℝ) (hjoint : ∀ x y, 0 ≤ joint x y) :
    finite_cond_entropy joint =
      finite_shannon_entropy (Function.uncurry joint) -
        finite_shannon_entropy (fun y => ∑ x : X, joint x y) := by
  suffices h :
      ∑ y : Y, ∑ x : X, joint x y * Real.log (joint x y / ∑ x' : X, joint x' y) =
        (∑ y : Y, ∑ x : X, joint x y * Real.log (joint x y)) -
          ∑ y : Y, (∑ x : X, joint x y) * Real.log (∑ x' : X, joint x' y) by
    unfold finite_cond_entropy finite_shannon_entropy
    rw [Fintype.sum_prod_type_right]
    simp only [Function.uncurry]
    rw [h]
    ring
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h0 : joint x y = 0
  · simp [h0]
  · have hpos : 0 < joint x y := lt_of_le_of_ne (hjoint x y) (Ne.symm h0)
    have hmarg_pos : 0 < ∑ x' : X, joint x' y :=
      lt_of_lt_of_le hpos (Finset.single_le_sum (fun x' _ => hjoint x' y) (Finset.mem_univ x))
    rw [Real.log_div h0 (ne_of_gt hmarg_pos)]
    ring

/-- Conditional mutual-information sandwich identity (Step P1(a)):
    For any nonnegative joint distribution `w : α → β → γ → ℝ` representing `(P, Q₁, Q₂)`
    where `Q₂` refines `Q₁` via `π : γ → β` (i.e. `w a b c = 0` whenever `π c ≠ b`),
    `H(Q₂ | Q₁) - H(Q₂ | Q₁, P) = H(P | Q₁) - H(P | Q₂)`. -/
theorem conditional_mutual_info_identity
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (w : α → β → γ → ℝ) (hw : ∀ a b c, 0 ≤ w a b c)
    (π : γ → β) (hrefine : ∀ a b c, π c ≠ b → w a b c = 0) :
    finite_cond_entropy (fun c b => ∑ a : α, w a b c) -
      finite_cond_entropy (fun c (p : α × β) => w p.1 p.2 c) =
    finite_cond_entropy (fun a b => ∑ c : γ, w a b c) -
      finite_cond_entropy (fun a c => ∑ b : β, w a b c) := by
  classical
  have h1 := finite_cond_entropy_eq_sub (fun c b => ∑ a : α, w a b c)
    (fun c b => Finset.sum_nonneg fun a _ => hw a b c)
  have h2 := finite_cond_entropy_eq_sub (fun c (p : α × β) => w p.1 p.2 c)
    (fun c p => hw p.1 p.2 c)
  have h3 := finite_cond_entropy_eq_sub (fun a b => ∑ c : γ, w a b c)
    (fun a b => Finset.sum_nonneg fun c _ => hw a b c)
  have h4 := finite_cond_entropy_eq_sub (fun a c => ∑ b : β, w a b c)
    (fun a c => Finset.sum_nonneg fun b _ => hw a b c)
  have hQ1 :
      finite_shannon_entropy (fun b : β => ∑ c : γ, ∑ a : α, w a b c) =
        finite_shannon_entropy (fun b : β => ∑ a : α, ∑ c : γ, w a b c) := by
    congr 1
    funext b
    exact Finset.sum_comm
  have hQ2_refine :
      finite_shannon_entropy (Function.uncurry (fun c b => ∑ a : α, w a b c)) =
        finite_shannon_entropy (fun c : γ => ∑ a : α, ∑ b : β, w a b c) := by
    unfold finite_shannon_entropy
    rw [Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Function.uncurry]
    have hsum_b : ∑ b : β, (∑ a : α, w a b c) * Real.log (∑ a : α, w a b c) =
        (∑ a : α, w a (π c) c) * Real.log (∑ a : α, w a (π c) c) := by
      refine Finset.sum_eq_single (π c) ?_ (fun h => (h (Finset.mem_univ _)).elim)
      intro b _ hb
      have hzero : ∑ a : α, w a b c = 0 :=
        Finset.sum_eq_zero fun a _ => hrefine a b c hb.symm
      rw [hzero, zero_mul]
    have hmarg : ∑ a : α, ∑ b : β, w a b c = ∑ a : α, w a (π c) c := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_eq_single (π c) ?_ (fun h => (h (Finset.mem_univ _)).elim)
      intro b _ hb
      exact hrefine a b c hb.symm
    rw [hsum_b, hmarg]
  have hPQ2_refine :
      finite_shannon_entropy (Function.uncurry (fun c (p : α × β) => w p.1 p.2 c)) =
        finite_shannon_entropy (Function.uncurry (fun a c => ∑ b : β, w a b c)) := by
    unfold finite_shannon_entropy
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    simp only [Function.uncurry, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    have hsum_b : ∑ b : β, w a b c * Real.log (w a b c) =
        w a (π c) c * Real.log (w a (π c) c) := by
      refine Finset.sum_eq_single (π c) ?_ (fun h => (h (Finset.mem_univ _)).elim)
      intro b _ hb
      rw [hrefine a b c hb.symm, zero_mul]
    have hmarg : ∑ b : β, w a b c = w a (π c) c := by
      refine Finset.sum_eq_single (π c) ?_ (fun h => (h (Finset.mem_univ _)).elim)
      intro b _ hb
      exact hrefine a b c hb.symm
    rw [hsum_b, hmarg]
  have hPQ1_eq :
      finite_shannon_entropy (fun p : α × β => ∑ c : γ, w p.1 p.2 c) =
        finite_shannon_entropy (Function.uncurry (fun a b => ∑ c : γ, w a b c)) := rfl
  rw [h1, h2, h3, h4, hQ1, hQ2_refine, hPQ2_refine, hPQ1_eq]
  ring

/-- Cleared-denominator total-variation identity on a finite index set `J`. -/
theorem cleared_denominator_tv_identity {α : Type*} (p q : α → ℝ) (J : Finset α)
    (hP : 0 < ∑ x ∈ J, p x) (hQ : 0 < ∑ x ∈ J, q x) :
    let P_J := ∑ x ∈ J, p x
    let Q_J := ∑ x ∈ J, q x
    ∑ x ∈ J, |p x * Q_J - P_J * q x| =
      P_J * Q_J * ∑ x ∈ J, |p x / P_J - q x / Q_J| := by
  intro P_J Q_J
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hPQ : 0 < P_J * Q_J := mul_pos hP hQ
  rw [← abs_of_pos hPQ, ← abs_mul]
  congr 1
  have hP' : P_J ≠ 0 := ne_of_gt hP
  have hQ' : Q_J ≠ 0 := ne_of_gt hQ
  field_simp [hP', hQ']

/-- Exact algebraic Bayes ratio identity for positive reals `p_u, m_0, m_M, μ_N, μ_NM`. -/
theorem pushforward_bayes_ratio_identity {p_u m_0 m_M μ_N μ_NM : ℝ}
    (hp : 0 < p_u) (hm0 : 0 < m_0) (hμN : 0 < μ_N) (hμNM : 0 < μ_NM) :
    (p_u * m_M / μ_NM) / (p_u * m_0 / μ_N) = (m_M / m_0) * (μ_N / μ_NM) := by
  field_simp [ne_of_gt hp, ne_of_gt hm0, ne_of_gt hμN, ne_of_gt hμNM]

/-- Logarithmic Bayes ratio identity (`m_0 = 1` specialization of `pushforward_bayes_ratio_identity`). -/
theorem pushforward_bayes_ratio_log_identity {p_u m_M μ_N μ_NM : ℝ}
    (hp : 0 < p_u) (hmM : 0 < m_M) (hμN : 0 < μ_N) (hμNM : 0 < μ_NM) :
    -Real.log (μ_NM / μ_N) =
      -Real.log m_M + Real.log ((p_u * m_M / μ_NM) / (p_u / μ_N)) := by
  have hratio : (p_u * m_M / μ_NM) / (p_u / μ_N) = m_M * (μ_N / μ_NM) := by
    have h := pushforward_bayes_ratio_identity (m_0 := 1) (m_M := m_M) hp one_pos hμN hμNM
    simpa only [mul_one, div_one] using h
  rw [hratio, Real.log_mul (ne_of_gt hmM) (ne_of_gt (div_pos hμN hμNM)),
      Real.log_div (ne_of_gt hμN) (ne_of_gt hμNM),
      Real.log_div (ne_of_gt hμNM) (ne_of_gt hμN)]
  ring

end LocalFieldSelfAffine
