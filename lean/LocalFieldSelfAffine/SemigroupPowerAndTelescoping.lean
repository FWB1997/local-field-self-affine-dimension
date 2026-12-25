module

public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Field.Subfield.Basic

namespace LocalFieldSelfAffine

@[expose] public section

open scoped BigOperators Matrix

/-- Telescoping product identity for an antitone filtration of additive subgroups
in a finite additive commutative group. -/
theorem filtration_index_prod_le {G : Type*} [AddCommGroup G] [Fintype G]
    {r : ℕ} (V : Fin (r + 1) → AddSubgroup G) (hV : Antitone V)
    (H : AddSubgroup G) :
    Nat.card ↥(H ⊓ V (Fin.last r)) *
      ∏ i : Fin r, (H ⊓ V i.succ).relIndex (H ⊓ V i.castSucc) =
      Nat.card ↥(H ⊓ V 0) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Fin.prod_univ_castSucc]
    have hV' : Antitone (fun i : Fin (r + 1) => V i.castSucc) := fun i j hij =>
      hV (Fin.castSucc_le_castSucc_iff.mpr hij)
    have h_ih := ih (fun i => V i.castSucc) hV'
    have h_le : H ⊓ V (Fin.last (r + 1)) ≤ H ⊓ V (Fin.last r).castSucc := by
      apply inf_le_inf_left
      exact hV (Fin.le_last _)
    have h_step :
        Nat.card ↥(H ⊓ V (Fin.last (r + 1))) *
          (H ⊓ V (Fin.last (r + 1))).relIndex (H ⊓ V (Fin.last r).castSucc) =
          Nat.card ↥(H ⊓ V (Fin.last r).castSucc) := by
      have hmul := AddSubgroup.relIndex_mul_card
        (H := H ⊓ V (Fin.last (r + 1))) (K := H ⊓ V (Fin.last r).castSucc)
      rw [inf_eq_left.mpr h_le, mul_comm] at hmul
      exact hmul
    have h_last_succ : (Fin.last r).succ = Fin.last (r + 1) := rfl
    calc
      Nat.card ↥(H ⊓ V (Fin.last (r + 1))) *
          ((∏ i : Fin r, (H ⊓ V i.castSucc.succ).relIndex (H ⊓ V i.castSucc.castSucc)) *
            (H ⊓ V (Fin.last r).succ).relIndex (H ⊓ V (Fin.last r).castSucc))
        = (Nat.card ↥(H ⊓ V (Fin.last (r + 1))) *
            (H ⊓ V (Fin.last (r + 1))).relIndex (H ⊓ V (Fin.last r).castSucc)) *
            ∏ i : Fin r, (H ⊓ V i.castSucc.succ).relIndex (H ⊓ V i.castSucc.castSucc) := by
          rw [h_last_succ]
          ring
      _ = Nat.card ↥(H ⊓ V (Fin.last r).castSucc) *
            ∏ i : Fin r, (H ⊓ V i.succ.castSucc).relIndex (H ⊓ V i.castSucc.castSucc) := by
          rw [h_step]
          rfl
      _ = Nat.card ↥(H ⊓ V 0) := by
          simpa using h_ih

/-- Lower bound on `Nat.card H` from dyadic band relative indices over any subset of bands `S`. -/
theorem dyadic_band_card_ge {G : Type*} [AddCommGroup G] [Fintype G]
    {r : ℕ} (V : Fin (r + 1) → AddSubgroup G) (hV : Antitone V)
    (H : AddSubgroup G) (S : Finset (Fin r)) (q : ℕ) (w : Fin r → ℕ)
    (hS : ∀ i ∈ S, q ^ (w i) ≤ (H ⊓ V i.succ).relIndex (H ⊓ V i.castSucc)) :
    ∏ i ∈ S, q ^ (w i) ≤ Nat.card H := by
  have hcard_pos : ∀ K : AddSubgroup G, 0 < Nat.card ↥K := fun K => Nat.card_pos
  have hrel_one_le : ∀ A B : AddSubgroup G, 1 ≤ A.relIndex B := by
    intro A B
    have hmul := AddSubgroup.relIndex_mul_card (H := A) (K := B)
    have hpos : 0 < A.relIndex B * Nat.card ↥(A ⊓ B) := by
      rw [hmul]
      exact hcard_pos B
    exact Nat.pos_of_mul_pos_right hpos
  have h1 : ∏ i ∈ S, q ^ (w i) ≤
      ∏ i ∈ S, (H ⊓ V i.succ).relIndex (H ⊓ V i.castSucc) :=
    Finset.prod_le_prod hS
  have h2 : ∏ i ∈ S, (H ⊓ V i.succ).relIndex (H ⊓ V i.castSucc) ≤
      ∏ i : Fin r, (H ⊓ V i.succ).relIndex (H ⊓ V i.castSucc) := by
    apply Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ S)
    intro i _ _
    exact hrel_one_le _ _
  have h3 : ∏ i : Fin r, (H ⊓ V i.succ).relIndex (H ⊓ V i.castSucc) ≤
      Nat.card ↥(H ⊓ V 0) := by
    rw [← filtration_index_prod_le V hV H]
    exact Nat.le_mul_of_pos_left _ (hcard_pos _)
  have h4 : Nat.card ↥(H ⊓ V 0) ≤ Nat.card H := by
    have hmul := AddSubgroup.relIndex_mul_card (H := H ⊓ V 0) (K := H)
    rw [inf_eq_left.mpr inf_le_left] at hmul
    rw [← hmul]
    exact Nat.le_mul_of_pos_left _ (hrel_one_le _ _)
  exact h1.trans (h2.trans (h3.trans h4))

/-- Exact `1 / [K : F] = 1 / (e * f)` lower box-dimension scaling bound for Step P0. -/
theorem subfield_ramification_box_dim_bound {e f m q_F : ℕ}
    (he : 1 ≤ e) (hf : 1 ≤ f) (hq : 2 ≤ q_F) (hm : e ≤ m)
    {c_m : ℝ} (hc : (q_F : ℝ) ^ (m / e) ≤ c_m) :
    ((m / e : ℕ) : ℝ) / ((m : ℝ) * (f : ℝ)) ≤
      Real.log c_m / ((m : ℝ) * Real.log ((q_F ^ f : ℕ) : ℝ)) ∧
    1 / ((e * f : ℕ) : ℝ) - 1 / ((m : ℝ) * (f : ℝ)) ≤
      ((m / e : ℕ) : ℝ) / ((m : ℝ) * (f : ℝ)) := by
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hf_pos : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hq_gt_one : (1 : ℝ) < (q_F : ℝ) := by
    exact_mod_cast (show 1 < q_F by omega)
  have hlog_pos : 0 < Real.log (q_F : ℝ) := Real.log_pos hq_gt_one
  have hpow_pos : (0 : ℝ) < (q_F : ℝ) ^ (m / e) := pow_pos (by linarith) _
  constructor
  · have hlog_le : ((m / e : ℕ) : ℝ) * Real.log (q_F : ℝ) ≤ Real.log c_m := by
      have h1 : Real.log ((q_F : ℝ) ^ (m / e)) ≤ Real.log c_m :=
        Real.log_le_log hpow_pos hc
      rwa [Real.log_pow] at h1
    have hlog_qK : Real.log ((q_F ^ f : ℕ) : ℝ) = (f : ℝ) * Real.log (q_F : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    rw [hlog_qK]
    have hden_pos : 0 < (m : ℝ) * ((f : ℝ) * Real.log (q_F : ℝ)) :=
      mul_pos hm_pos (mul_pos hf_pos hlog_pos)
    have h1 : (((m / e : ℕ) : ℝ) * Real.log (q_F : ℝ)) /
        ((m : ℝ) * ((f : ℝ) * Real.log (q_F : ℝ))) ≤
        Real.log c_m / ((m : ℝ) * ((f : ℝ) * Real.log (q_F : ℝ))) :=
      div_le_div_of_nonneg_right hlog_le (le_of_lt hden_pos)
    have heq : (((m / e : ℕ) : ℝ) * Real.log (q_F : ℝ)) /
        ((m : ℝ) * ((f : ℝ) * Real.log (q_F : ℝ))) =
        ((m / e : ℕ) : ℝ) / ((m : ℝ) * (f : ℝ)) := by
      field_simp [ne_of_gt hlog_pos, ne_of_gt hm_pos, ne_of_gt hf_pos]
    rwa [heq] at h1
  · have hdiv_nat : m ≤ e * (m / e) + e := by
      have hrem : m % e < e := Nat.mod_lt m (by omega)
      have hdm : e * (m / e) + m % e = m := Nat.div_add_mod m e
      omega
    have hdiv_real : (m : ℝ) ≤ (e : ℝ) * ((m / e : ℕ) : ℝ) + (e : ℝ) := by
      exact_mod_cast hdiv_nat
    have hden : 0 < (m : ℝ) * ((e : ℝ) * (f : ℝ)) :=
      mul_pos hm_pos (mul_pos he_pos hf_pos)
    rw [Nat.cast_mul, sub_le_iff_le_add]
    have hle : (m : ℝ) / ((m : ℝ) * ((e : ℝ) * (f : ℝ))) ≤
        ((e : ℝ) * ((m / e : ℕ) : ℝ) + (e : ℝ)) / ((m : ℝ) * ((e : ℝ) * (f : ℝ))) :=
      div_le_div_of_nonneg_right hdiv_real (le_of_lt hden)
    have hlhs : (m : ℝ) / ((m : ℝ) * ((e : ℝ) * (f : ℝ))) = 1 / ((e : ℝ) * (f : ℝ)) := by
      field_simp [ne_of_gt hm_pos, ne_of_gt he_pos, ne_of_gt hf_pos]
    have hrhs : ((e : ℝ) * ((m / e : ℕ) : ℝ) + (e : ℝ)) / ((m : ℝ) * ((e : ℝ) * (f : ℝ))) =
        ((m / e : ℕ) : ℝ) / ((m : ℝ) * (f : ℝ)) + 1 / ((m : ℝ) * (f : ℝ)) := by
      field_simp [ne_of_gt hm_pos, ne_of_gt he_pos, ne_of_gt hf_pos]
    rwa [hlhs, hrhs] at hle

/-- Orthogonal idempotent decomposition for a `2 × 2` matrix with two distinct eigenvalues,
ruling out a division algebra in Wedderburn's theorem. -/
theorem wedderburn_orthogonal_idempotents {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) (lam1 lam2 : K) (hneq : lam1 ≠ lam2)
    (hpoly : M ^ 2 - (lam1 + lam2) • M + (lam1 * lam2) • (1 : Matrix (Fin 2) (Fin 2) K) = 0) :
    let e1 : Matrix (Fin 2) (Fin 2) K := (lam1 - lam2)⁻¹ • (M - lam2 • 1)
    let e2 : Matrix (Fin 2) (Fin 2) K := (lam2 - lam1)⁻¹ • (M - lam1 • 1)
    e1 * e1 = e1 ∧ e2 * e2 = e2 ∧ e1 * e2 = 0 ∧ e2 * e1 = 0 ∧ e1 + e2 = 1 ∧
      (M ≠ lam2 • 1 → e1 ≠ 0) ∧ (M ≠ lam1 • 1 → e2 ≠ 0) := by
  intro e1 e2
  have h12 : lam1 - lam2 ≠ 0 := sub_ne_zero.mpr hneq
  have h21 : lam2 - lam1 ≠ 0 := sub_ne_zero.mpr hneq.symm
  have hprod12 : (M - lam2 • (1 : Matrix (Fin 2) (Fin 2) K)) * (M - lam1 • 1) = 0 := by
    have hcalc : (M - lam2 • (1 : Matrix (Fin 2) (Fin 2) K)) * (M - lam1 • 1) =
        M ^ 2 - (lam1 + lam2) • M + (lam1 * lam2) • 1 := by
      simp only [sq, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_smul, add_smul]
      abel
    rw [hcalc, hpoly]
  have hprod21 : (M - lam1 • (1 : Matrix (Fin 2) (Fin 2) K)) * (M - lam2 • 1) = 0 := by
    have hcalc : (M - lam1 • (1 : Matrix (Fin 2) (Fin 2) K)) * (M - lam2 • 1) =
        M ^ 2 - (lam1 + lam2) • M + (lam1 * lam2) • 1 := by
      simp only [sq, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, smul_smul, add_smul]
      rw [mul_comm lam2 lam1]
      abel
    rw [hcalc, hpoly]
  have he1e2 : e1 * e2 = 0 := by
    dsimp [e1, e2]
    rw [Matrix.smul_mul, Matrix.mul_smul, hprod12, smul_zero, smul_zero]
  have he2e1 : e2 * e1 = 0 := by
    dsimp [e1, e2]
    rw [Matrix.smul_mul, Matrix.mul_smul, hprod21, smul_zero, smul_zero]
  have hsum : e1 + e2 = 1 := by
    dsimp [e1, e2]
    have hinv : (lam2 - lam1)⁻¹ = -((lam1 - lam2)⁻¹) := by
      rw [← neg_sub lam1 lam2, inv_neg]
    rw [hinv, neg_smul, ← sub_eq_add_neg, ← smul_sub]
    have hsub : (M - lam2 • (1 : Matrix (Fin 2) (Fin 2) K)) - (M - lam1 • 1) =
        (lam1 - lam2) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [sub_smul]
      abel
    rw [hsub, smul_smul, inv_mul_cancel₀ h12, one_smul]
  have he1e1 : e1 * e1 = e1 := by
    calc
      e1 * e1 = e1 * (e1 + e2) - e1 * e2 := by rw [mul_add, add_sub_cancel_right]
      _ = e1 * 1 - 0 := by rw [hsum, he1e2]
      _ = e1 := by simp
  have he2e2 : e2 * e2 = e2 := by
    calc
      e2 * e2 = e2 * (e1 + e2) - e2 * e1 := by rw [mul_add, add_sub_cancel_left]
      _ = e2 * 1 - 0 := by rw [hsum, he2e1]
      _ = e2 := by simp
  refine ⟨he1e1, he2e2, he1e2, he2e1, hsum, ?_, ?_⟩
  · intro hM he1z
    apply hM
    have h0 : (lam1 - lam2) • e1 = 0 := by rw [he1z, smul_zero]
    dsimp [e1] at h0
    rw [smul_smul, mul_inv_cancel₀ h12, one_smul] at h0
    exact sub_eq_zero.mp h0
  · intro hM he2z
    apply hM
    have h0 : (lam2 - lam1) • e2 = 0 := by rw [he2z, smul_zero]
    dsimp [e2] at h0
    rw [smul_smul, mul_inv_cancel₀ h21, one_smul] at h0
    exact sub_eq_zero.mp h0

/-- Trace elimination for projective conjugation: if `h * B * h⁻¹ = α • C` with `B, C`
having entries in `F` and `trace B ≠ 0`, then `α ∈ F` and all entries of `h * B * h⁻¹` lie in `F`. -/
theorem trace_scalar_elimination {K : Type*} [Field K] (F : Subfield K)
    (h B C : Matrix (Fin 2) (Fin 2) K) (α : K)
    (hh : IsUnit h.det)
    (hB : ∀ i j, B i j ∈ F) (hC : ∀ i j, C i j ∈ F)
    (hconj : h * B * h⁻¹ = α • C)
    (htr : Matrix.trace B ≠ 0) :
    α ∈ F ∧ ∀ i j, (h * B * h⁻¹) i j ∈ F := by
  have htr_conj : Matrix.trace (h * B * h⁻¹) = Matrix.trace B := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul h hh, Matrix.one_mul]
  have htr_eq : Matrix.trace B = α * Matrix.trace C := by
    rw [← htr_conj, hconj, Matrix.trace_smul, smul_eq_mul]
  have htrC_ne : Matrix.trace C ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at htr_eq
    exact htr htr_eq
  have htrB_mem : Matrix.trace B ∈ F := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    exact F.add_mem (hB 0 0) (hB 1 1)
  have htrC_mem : Matrix.trace C ∈ F := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    exact F.add_mem (hC 0 0) (hC 1 1)
  have hα : α ∈ F := by
    have hα_eq : α = Matrix.trace B / Matrix.trace C :=
      (eq_div_iff htrC_ne).mpr htr_eq.symm
    rw [hα_eq]
    exact F.div_mem htrB_mem htrC_mem
  refine ⟨hα, ?_⟩
  intro i j
  rw [hconj, Matrix.smul_apply, smul_eq_mul]
  exact F.mul_mem hα (hC i j)

/-- A `2 × 2` matrix over a field commuting with the two matrix units `E_{11}` and `E_{12}`
is scalar. -/
theorem centralizer_mat2_eq_scalar {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K)
    (h00 : M * !![(1 : K), 0; 0, 0] = !![(1 : K), 0; 0, 0] * M)
    (h01 : M * !![(0 : K), 1; 0, 0] = !![(0 : K), 1; 0, 0] * M) :
    M = (M 0 0) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  have hm01 : M 0 1 = 0 := by
    have h := congrFun (congrFun h00 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h.symm
  have hm10 : M 1 0 = 0 := by
    have h := congrFun (congrFun h00 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have hdiag : M 0 0 = M 1 1 := by
    have h := congrFun (congrFun h01 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hm01, hm10, hdiag]

/-- Elementary `2 × 2` Skolem-Noether descent over an arbitrary field extension `K / F`:
if `h ∈ GL₂(K)` conjugates all four standard matrix units into `M₂(F)`, then `h = c • B`
for some `c ∈ Kˣ` and `B ∈ GL₂(F)`. -/
theorem skolem_noether_gl2_descent {K : Type*} [Field K] (F : Subfield K)
    (h : Matrix (Fin 2) (Fin 2) K) (hdet : h.det ≠ 0)
    (h00 : ∀ i j, (h * !![(1 : K), 0; 0, 0] * h⁻¹) i j ∈ F)
    (h01 : ∀ i j, (h * !![(0 : K), 1; 0, 0] * h⁻¹) i j ∈ F)
    (h10 : ∀ i j, (h * !![(0 : K), 0; 1, 0] * h⁻¹) i j ∈ F)
    (h11 : ∀ i j, (h * !![(0 : K), 0; 0, 1] * h⁻¹) i j ∈ F) :
    ∃ (c : K) (B : Matrix (Fin 2) (Fin 2) K),
      c ≠ 0 ∧ (∀ i j, B i j ∈ F) ∧ B.det ≠ 0 ∧ h = c • B := by
  have hh : IsUnit h.det := isUnit_iff_ne_zero.mpr hdet
  have hex : ∃ s₀ j₀ : Fin 2, h⁻¹ s₀ j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinv_zero : h⁻¹ = 0 := by
      ext s j
      exact hall s j
    have hone : h * h⁻¹ = (1 : Matrix (Fin 2) (Fin 2) K) := Matrix.mul_nonsing_inv h hh
    rw [hinv_zero, Matrix.mul_zero] at hone
    have h00' := congrFun (congrFun hone 0) 0
    simp at h00'
  rcases hex with ⟨s₀, j₀, hsj⟩
  let c : K := (h⁻¹ s₀ j₀)⁻¹
  let B : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i r => h i r * h⁻¹ s₀ j₀
  have hc : c ≠ 0 := inv_ne_zero hsj
  have hB_mem : ∀ i r, B i r ∈ F := by
    intro i r
    have hmul_eq : ∀ (r' s' i' j' : Fin 2),
        (h * (Matrix.of fun a b => if a = r' ∧ b = s' then (1 : K) else 0) * h⁻¹) i' j' =
          h i' r' * h⁻¹ s' j' := by
      intro r' s' i' j'
      fin_cases r' <;> fin_cases s' <;> fin_cases i' <;> fin_cases j' <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hB_eq : B i r = h i r * h⁻¹ s₀ j₀ := rfl
    rw [hB_eq, ← hmul_eq r s₀ i j₀]
    fin_cases r <;> fin_cases s₀
    · convert h00 i j₀ using 4; ext a b; fin_cases a <;> fin_cases b <;> simp
    · convert h01 i j₀ using 4; ext a b; fin_cases a <;> fin_cases b <;> simp
    · convert h10 i j₀ using 4; ext a b; fin_cases a <;> fin_cases b <;> simp
    · convert h11 i j₀ using 4; ext a b; fin_cases a <;> fin_cases b <;> simp
  have h_eq : h = c • B := by
    ext i r
    simp only [c, B, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rw [mul_left_comm, inv_mul_cancel₀ hsj, mul_one]
  have hBdet : B.det ≠ 0 := by
    intro hB0
    apply hdet
    rw [h_eq, Matrix.det_smul, hB0, mul_zero]
  exact ⟨c, B, hc, hB_mem, hBdet, h_eq⟩

/-- Semigroup power conjugation step: for `N ≥ 1` and `h ∈ GL₂(K)`,
`h * u * h⁻¹ = (h * u * h ^ (N - 1)) * (h ^ N)⁻¹`, showing `Ad(h)(u)` factors through `Γ ^ N`. -/
theorem semigroup_power_ad_conj_step {K : Type*} [Field K]
    (h u : Matrix (Fin 2) (Fin 2) K) (N : ℕ) (hN : 1 ≤ N) (hdet : h.det ≠ 0) :
    h * u * h⁻¹ = (h * u * h ^ (N - 1)) * (h ^ N)⁻¹ := by
  have hh : IsUnit h.det := isUnit_iff_ne_zero.mpr hdet
  have hhN : IsUnit (h ^ N).det := by
    rw [Matrix.det_pow]
    exact hh.pow N
  have hpow : h ^ N = h * h ^ (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN]
    rw [pow_succ']
  calc
    h * u * h⁻¹
      = (h * u * h⁻¹) * (h ^ N * (h ^ N)⁻¹) := by
        rw [Matrix.mul_nonsing_inv (h ^ N) hhN, Matrix.mul_one]
    _ = ((h * u) * (h⁻¹ * h) * h ^ (N - 1)) * (h ^ N)⁻¹ := by
        rw [hpow]
        simp only [Matrix.mul_assoc]
    _ = (h * u * h ^ (N - 1)) * (h ^ N)⁻¹ := by
        rw [Matrix.nonsing_inv_mul h hh, Matrix.mul_one]

end

end LocalFieldSelfAffine
