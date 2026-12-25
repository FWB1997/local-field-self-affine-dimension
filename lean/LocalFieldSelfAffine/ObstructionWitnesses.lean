module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace LocalFieldSelfAffine

@[expose] public section

/-! ### 1-3. Frobenius graph subgroup, shear non-invariance, and zoom flattening -/

/-- The Frobenius graph `{(x, y) ∈ R × R | y = x ^ p}` as an additive subgroup of `R × R`
in characteristic `p` (for `p` prime). -/
def frobeniusGraph (R : Type*) (p : ℕ) [CommRing R] [CharP R p] [Fact p.Prime] :
    AddSubgroup (R × R) where
  carrier := {v : R × R | v.2 = v.1 ^ p}
  zero_mem' := by
    change (0 : R) = (0 : R) ^ p
    rw [zero_pow (Fact.out : p.Prime).ne_zero]
  add_mem' := by
    intro a b ha hb
    change a.2 + b.2 = (a.1 + b.1) ^ p
    rw [add_pow_char, ha, hb]
  neg_mem' := by
    intro a ha
    change -a.2 = (-a.1) ^ p
    have h0 : (a.1 + (-a.1)) ^ p = 0 := by
      rw [add_neg_cancel, zero_pow (Fact.out : p.Prime).ne_zero]
    rw [add_pow_char] at h0
    have hneg : (-a.1) ^ p = -(a.1 ^ p) := eq_neg_of_add_eq_zero_right h0
    rw [hneg, ha]

/-- The carrier of `frobeniusGraph R p` is `{v : R × R | v.2 = v.1 ^ p}`. -/
theorem frobeniusGraph_isAddSubgroup (R : Type*) (p : ℕ) [CommRing R] [CharP R p] [Fact p.Prime] :
    (frobeniusGraph R p : Set (R × R)) = {v : R × R | v.2 = v.1 ^ p} :=
  rfl

/-- The unit shear `(x, y) ↦ (x, x + y)` on `R × R`. -/
def shearMap {R : Type*} [Add R] (v : R × R) : R × R :=
  (v.1, v.1 + v.2)

/-- Over any nontrivial commutative ring of prime characteristic `p`, the shear `(x, y) ↦ (x, x + y)`
does not preserve `frobeniusGraph R p`, witnessed by `(1, 1)`. -/
theorem frobeniusGraph_not_preserved_by_shear (R : Type*) (p : ℕ)
    [CommRing R] [CharP R p] [Fact p.Prime] [Nontrivial R] :
    ¬ (∀ v ∈ frobeniusGraph R p, shearMap v ∈ frobeniusGraph R p) := by
  intro hpres
  have h11 : ((1 : R), (1 : R)) ∈ frobeniusGraph R p := by
    change (1 : R) = (1 : R) ^ p
    rw [one_pow]
  have hshear : shearMap ((1 : R), (1 : R)) ∈ frobeniusGraph R p := hpres _ h11
  change (1 : R) + 1 = (1 : R) ^ p at hshear
  rw [one_pow] at hshear
  have hsub := congrArg (fun z : R => z - 1) hshear
  simp at hsub

/-- Zoom flattening of the Frobenius graph: if `x = t ^ k * u` and `p ≥ 2`, then
`x ^ p = t ^ (2 * k) * (t ^ ((p - 2) * k) * u ^ p)`, so `V_Frob ∩ (t^k O_K)^2` collapses to
`y ≡ 0 (mod t^{2k})`. -/
theorem frobeniusGraph_zoom_flattening {R : Type*} [CommRing R] {t x u : R} {p k : ℕ}
    (hp : 2 ≤ p) (hx : x = t ^ k * u) :
    x ^ p = t ^ (2 * k) * (t ^ ((p - 2) * k) * u ^ p) := by
  subst hx
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 2
  rw [← Nat.add_mul, Nat.add_sub_of_le hp, Nat.mul_comm]

/-! ### 4. Scalar-twist invariance of `W = F^2` -/

/-- Scalar-twist invariance of `W = F^2`: for any subfield `F` of a field `K`, any nonzero scalar
`c : K`, and any `2 × 2` matrix `B` with entries in `F`, the scalar-twisted matrix `A = c • B`
satisfies `c⁻¹ • A.mulVec v ∈ F^2` whenever `v ∈ F^2`. -/
theorem scalarTwist_preserves_subfield_sq {K : Type*} [Field K] (F : Subfield K)
    {c : K} (hc : c ≠ 0) (B : Matrix (Fin 2) (Fin 2) K)
    (hB : ∀ i j, B i j ∈ F) :
    let A : Matrix (Fin 2) (Fin 2) K := c • B
    ∀ v : Fin 2 → K, (∀ i, v i ∈ F) → ∀ i, (c⁻¹ • A.mulVec v) i ∈ F := by
  intro A v hv i
  have hcancel : c⁻¹ • A.mulVec v = B.mulVec v := by
    change c⁻¹ • (c • B).mulVec v = B.mulVec v
    rw [Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hcancel]
  change (∑ j : Fin 2, B i j * v j) ∈ F
  exact F.sum_mem fun j _ => F.mul_mem (hB i j) (hv j)

/-! ### 5-8. Theorem C3 uniform generators, cross-ratio field recovery, independence, and mod `π_F` semigroup -/

/-- Unimodular shear-conjugation matrix `G(u) = !![1, u; 1, 1 + u]` for Theorem C3. -/
def G_mat {R : Type*} [CommRing R] (u : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, u; 1, 1 + u]

/-- Explicit inverse `G(u)⁻¹ = !![1 + u, -u; -1, 1]` for Theorem C3. -/
def G_inv {R : Type*} [CommRing R] (u : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1 + u, -u; -1, 1]

/-- Diagonal base contraction `B_1 = diag(π_F^2, π_F^4)` for Theorem C3. -/
def B1_mat {R : Type*} [CommRing R] (π_F : R) : Matrix (Fin 2) (Fin 2) R :=
  !![π_F ^ 2, 0; 0, π_F ^ 4]

/-- Conjugated generator `G(u) B_1 G(u)⁻¹` for Theorem C3. -/
def B_conj {R : Type*} [CommRing R] (u π_F : R) : Matrix (Fin 2) (Fin 2) R :=
  G_mat u * B1_mat π_F * G_inv u

/-- `det (G_mat u) = 1` over any commutative ring `R`. -/
theorem theoremC3_G_det_one {R : Type*} [CommRing R] (u : R) :
    (G_mat u).det = 1 := by
  simp [G_mat, Matrix.det_fin_two]

/-- `G_mat u` and `G_inv u` are two-sided matrix inverses over any commutative ring `R`. -/
theorem theoremC3_G_inv {R : Type*} [CommRing R] (u : R) :
    G_mat u * G_inv u = 1 ∧ G_inv u * G_mat u = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G_mat, G_inv, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G_mat, G_inv, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- Homogeneous `2 × 2` determinant of two vectors in `R^2`. -/
def det2 {R : Type*} [CommRing R] (a b : Fin 2 → R) : R :=
  a 0 * b 1 - a 1 * b 0

/-- Projective cross-ratio `[a, b; c, d] = (det(a, c) * det(b, d)) / (det(a, d) * det(b, c))`
of four projective points represented by vectors in `F^2`. -/
def projCrossRatio {F : Type*} [Field F] (a b c d : Fin 2 → F) : F :=
  (det2 a c * det2 b d) / (det2 a d * det2 b c)

/-- Eigenvector verification for `B_1` and `G(u) B_1 G(u)⁻¹`, exact cross-ratio evaluation for
`B_3 = G(π_F) B_1 G(π_F)⁻¹` and `B_2 = G(ζ π_F) B_1 G(ζ π_F)⁻¹`, and explicit field recovery
`cr13⁻¹ - 1 = π_F` and `(cr12⁻¹ - 1) / π_F = ζ` over any field `F`. -/
theorem theoremC3_crossRatio_recovery {F : Type*} [Field F] {π_F ζ : F}
    (hπ : π_F ≠ 0) (h1 : 1 + π_F ≠ 0) (h2 : 1 + ζ * π_F ≠ 0) :
    let e1 : Fin 2 → F := ![1, 0]
    let e2 : Fin 2 → F := ![0, 1]
    let v3p : Fin 2 → F := (G_mat π_F).mulVec e1
    let v3m : Fin 2 → F := (G_mat π_F).mulVec e2
    let v2p : Fin 2 → F := (G_mat (ζ * π_F)).mulVec e1
    let v2m : Fin 2 → F := (G_mat (ζ * π_F)).mulVec e2
    let cr13 : F := (1 + π_F)⁻¹
    let cr12 : F := (1 + ζ * π_F)⁻¹
    (B1_mat π_F).mulVec e1 = π_F ^ 2 • e1 ∧
    (B1_mat π_F).mulVec e2 = π_F ^ 4 • e2 ∧
    (B_conj π_F π_F).mulVec v3p = π_F ^ 2 • v3p ∧
    (B_conj π_F π_F).mulVec v3m = π_F ^ 4 • v3m ∧
    (B_conj (ζ * π_F) π_F).mulVec v2p = π_F ^ 2 • v2p ∧
    (B_conj (ζ * π_F) π_F).mulVec v2m = π_F ^ 4 • v2m ∧
    projCrossRatio e1 v3p e2 v3m = cr13 ∧
    projCrossRatio e1 v2p e2 v2m = cr12 ∧
    cr13 ≠ 0 ∧ cr12 ≠ 0 ∧
    cr13⁻¹ - 1 = π_F ∧
    (cr12⁻¹ - 1) / π_F = ζ := by
  intro e1 e2 v3p v3m v2p v2m cr13 cr12
  have hB1e1 : (B1_mat π_F).mulVec e1 = π_F ^ 2 • e1 := by
    ext i; fin_cases i <;> simp [B1_mat, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hB1e2 : (B1_mat π_F).mulVec e2 = π_F ^ 4 • e2 := by
    ext i; fin_cases i <;> simp [B1_mat, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hconj_eig : ∀ (u : F) (v : Fin 2 → F) (lam : F),
      (B1_mat π_F).mulVec v = lam • v →
      (B_conj u π_F).mulVec ((G_mat u).mulVec v) = lam • ((G_mat u).mulVec v) := by
    intro u v lam hv
    rw [B_conj, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      (theoremC3_G_inv u).2, Matrix.mul_one, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  have hcr : ∀ u : F,
      projCrossRatio e1 ((G_mat u).mulVec e1) e2 ((G_mat u).mulVec e2) = (1 + u)⁻¹ := by
    intro u
    simp [projCrossRatio, det2, G_mat, e1, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hB1e1, hB1e2, hconj_eig π_F e1 _ hB1e1, hconj_eig π_F e2 _ hB1e2,
    hconj_eig (ζ * π_F) e1 _ hB1e1, hconj_eig (ζ * π_F) e2 _ hB1e2,
    hcr π_F, hcr (ζ * π_F), inv_ne_zero h1, inv_ne_zero h2, ?_, ?_⟩
  · simp [cr13]
  · simp [cr12, mul_div_cancel_right₀ _ hπ]

/-- Explicit computation of `B_2 e_1` and the determinant `det([e_1, B_2 e_1])`, establishing linear
independence of `e_1` and `B_2 e_1` whenever `π_F ≠ 0` and `1 + ζ π_F - π_F^2 - ζ π_F^3 ≠ 0`. -/
theorem theoremC3_B2_e1_explicit_and_indep {R : Type*} [CommRing R] (π_F ζ : R) :
    let B1 : Matrix (Fin 2) (Fin 2) R := !![π_F ^ 2, 0; 0, π_F ^ 4]
    let B2 : Matrix (Fin 2) (Fin 2) R := G_mat (ζ * π_F) * B1 * G_inv (ζ * π_F)
    B2.mulVec ![1, 0] =
      ![π_F ^ 2 * (1 + ζ * π_F - ζ * π_F ^ 3),
        π_F ^ 2 * (1 + ζ * π_F - π_F ^ 2 - ζ * π_F ^ 3)] ∧
    Matrix.det (Matrix.of ![![1, 0], B2.mulVec ![1, 0]]) =
      π_F ^ 2 * (1 + ζ * π_F - π_F ^ 2 - ζ * π_F ^ 3) := by
  intro B1 B2
  have hvec : B2.mulVec ![1, 0] =
      ![π_F ^ 2 * (1 + ζ * π_F - ζ * π_F ^ 3),
        π_F ^ 2 * (1 + ζ * π_F - π_F ^ 2 - ζ * π_F ^ 3)] := by
    ext i
    fin_cases i <;>
      (simp [B2, B1, G_mat, G_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
  refine ⟨hvec, ?_⟩
  rw [hvec]
  simp [Matrix.det_fin_two]

/-- Mod-`π_F` normalized generator `E_1 = !![1, 0; 0, 0]`. -/
def E1_mat {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 0, 0]

/-- Mod-`π_F` normalized generator `E_2 = !![1, 0; 1, 0]`. -/
def E2_mat {R : Type*} [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 1, 0]

/-- Left-zero multiplication table for `{E_1, E_2}`: `E_i * E_j = E_i`. -/
theorem theoremC3_E_mul_table {R : Type*} [CommRing R] :
    (E1_mat : Matrix (Fin 2) (Fin 2) R) * E1_mat = E1_mat ∧
    (E1_mat : Matrix (Fin 2) (Fin 2) R) * E2_mat = E1_mat ∧
    (E2_mat : Matrix (Fin 2) (Fin 2) R) * E1_mat = E2_mat ∧
    (E2_mat : Matrix (Fin 2) (Fin 2) R) * E2_mat = E2_mat := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E1_mat, E2_mat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every nonempty finite product of elements from `{E_1, E_2}` equals either `E_1` or `E_2`, and
hence is never zero over any nontrivial commutative ring `R`. -/
theorem theoremC3_mod_piF_semigroup_nonzero {R : Type*} [CommRing R] [Nontrivial R]
    (l : List (Matrix (Fin 2) (Fin 2) R)) (hne : l ≠ [])
    (hmem : ∀ M ∈ l, M = E1_mat ∨ M = E2_mat) :
    (l.prod = E1_mat ∨ l.prod = E2_mat) ∧ l.prod ≠ 0 := by
  have hprod : ∀ (xs : List (Matrix (Fin 2) (Fin 2) R)),
      xs ≠ [] → (∀ M ∈ xs, M = E1_mat ∨ M = E2_mat) →
      xs.prod = E1_mat ∨ xs.prod = E2_mat := by
    intro xs
    induction xs with
    | nil =>
      intro h; exact absurd rfl h
    | cons M rest ih =>
      intro _ hm
      cases rest with
      | nil =>
        simp only [List.prod_singleton]
        exact hm M (List.mem_cons_self ..)
      | cons N tail =>
        have hM := hm M (List.mem_cons_self ..)
        have hrest := ih (List.cons_ne_nil N tail) (fun X hX => hm X (List.mem_cons_of_mem M hX))
        have htab := theoremC3_E_mul_table (R := R)
        rw [List.prod_cons]
        rcases hM with rfl | rfl <;> rcases hrest with hE | hE <;> rw [hE]
        · exact Or.inl htab.1
        · exact Or.inl htab.2.1
        · exact Or.inr htab.2.2.1
        · exact Or.inr htab.2.2.2
  have hres := hprod l hne hmem
  refine ⟨hres, ?_⟩
  intro hzero
  have h00 : l.prod 0 0 = 0 := by simp [hzero]
  rcases hres with hE | hE <;> rw [hE] at h00
  · simp [E1_mat] at h00
  · simp [E2_mat] at h00

/-! ### 9. Strict Lyapunov / Ledrappier-Young gap for Theorem C3 -/

/-- For all real `q_F ≥ 2` and `d ≥ 2`, `log(q_F^4 - 2) / (2 * d * log q_F) > 1 / d`. -/
theorem theoremC3_lyapunov_strict_gap_real {q_F d : ℝ} (hq : 2 ≤ q_F) (hd : 2 ≤ d) :
    Real.log (q_F ^ 4 - 2) / (2 * d * Real.log q_F) > 1 / d := by
  have hd_pos : 0 < d := by linarith
  have hq_gt1 : 1 < q_F := by linarith
  have hlog_pos : 0 < Real.log q_F := Real.log_pos hq_gt1
  have hden_pos : 0 < 2 * d * Real.log q_F := by positivity
  have hq2_pos : 0 < q_F ^ 2 := by positivity
  have hpoly : q_F ^ 2 < q_F ^ 4 - 2 := by
    have hq2_ge4 : 4 ≤ q_F ^ 2 := by nlinarith
    have hfac : q_F ^ 4 - 2 - q_F ^ 2 = (q_F ^ 2 - 2) * (q_F ^ 2 + 1) := by ring
    nlinarith
  have hlog_lt : Real.log (q_F ^ 2) < Real.log (q_F ^ 4 - 2) :=
    Real.log_lt_log hq2_pos hpoly
  have hlog_sq : Real.log (q_F ^ 2) = 2 * Real.log q_F := by
    rw [Real.log_pow]
    norm_num
  rw [hlog_sq] at hlog_lt
  rw [gt_iff_lt, div_lt_div_iff₀ hd_pos hden_pos]
  nlinarith

/-! ### 10. Discrete Shannon entropy subadditivity on product spaces -/

/-- Discrete Shannon entropy `H(p) = ∑ x, (- p x * log (p x))` of a weight function on a finite
type. -/
noncomputable def discreteEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ x : ι, Real.negMulLog (p x)

/-- Subadditivity of discrete Shannon entropy for any finite joint distribution `w` on `α × β`
with marginals `pX a = ∑ b, w (a, b)` and `pY b = ∑ a, w (a, b)`:
`H(w) ≤ H(pX) + H(pY)`. -/
theorem discrete_entropy_subadditivity_prod {α β : Type*} [Fintype α] [Fintype β]
    (w : α × β → ℝ) (hw_nonneg : ∀ ab, 0 ≤ w ab) (hw_sum : ∑ ab, w ab = 1) :
    let pX : α → ℝ := fun a => ∑ b : β, w (a, b)
    let pY : β → ℝ := fun b => ∑ a : α, w (a, b)
    discreteEntropy w ≤ discreteEntropy pX + discreteEntropy pY := by
  intro pX pY
  have hpX_nonneg : ∀ a, 0 ≤ pX a := fun a =>
    Finset.sum_nonneg fun b _ => hw_nonneg (a, b)
  have hpY_nonneg : ∀ b, 0 ≤ pY b := fun b =>
    Finset.sum_nonneg fun a _ => hw_nonneg (a, b)
  have hpt : ∀ ab : α × β,
      Real.negMulLog (w ab) - (-w ab * Real.log (pX ab.1)) - (-w ab * Real.log (pY ab.2)) ≤
        pX ab.1 * pY ab.2 - w ab := by
    rintro ⟨a, b⟩
    rcases eq_or_lt_of_le (hw_nonneg (a, b)) with hzero | hpos
    · rw [← hzero]
      simp only [Real.negMulLog_zero, neg_zero, zero_mul, sub_zero]
      exact mul_nonneg (hpX_nonneg a) (hpY_nonneg b)
    · have hpX_pos : 0 < pX a :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun b' => w (a, b'))
          (fun b' _ => hw_nonneg (a, b')) (Finset.mem_univ b))
      have hpY_pos : 0 < pY b :=
        lt_of_lt_of_le hpos (Finset.single_le_sum (f := fun a' => w (a', b))
          (fun a' _ => hw_nonneg (a', b)) (Finset.mem_univ a))
      have hratio_pos : 0 < pX a * pY b / w (a, b) := by positivity
      have hlog_ineq : Real.log (pX a * pY b / w (a, b)) ≤ pX a * pY b / w (a, b) - 1 :=
        Real.log_le_sub_one_of_pos hratio_pos
      have hlog_expand :
          Real.log (pX a * pY b / w (a, b)) =
            Real.log (pX a) + Real.log (pY b) - Real.log (w (a, b)) := by
        rw [Real.log_div (mul_ne_zero hpX_pos.ne' hpY_pos.ne') hpos.ne',
          Real.log_mul hpX_pos.ne' hpY_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left hlog_ineq hpos.le
      rw [hlog_expand] at hmul
      have hcancel : w (a, b) * (pX a * pY b / w (a, b) - 1) = pX a * pY b - w (a, b) := by
        field_simp [hpos.ne']
      rw [hcancel] at hmul
      have hlhs :
          Real.negMulLog (w (a, b)) - (-w (a, b) * Real.log (pX a)) -
              (-w (a, b) * Real.log (pY b)) =
            w (a, b) * (Real.log (pX a) + Real.log (pY b) - Real.log (w (a, b))) := by
        simp only [Real.negMulLog]
        ring
      rw [hlhs]
      exact hmul
  have hsum_le :
      ∑ ab : α × β,
          (Real.negMulLog (w ab) - (-w ab * Real.log (pX ab.1)) - (-w ab * Real.log (pY ab.2))) ≤
        ∑ ab : α × β, (pX ab.1 * pY ab.2 - w ab) :=
    Finset.sum_le_sum fun ab _ => hpt ab
  have hsum_pX : ∑ a : α, pX a = 1 := by
    simpa only [pX, Fintype.sum_prod_type] using hw_sum
  have hsum_pY : ∑ b : β, pY b = 1 := by
    simpa only [pY, Fintype.sum_prod_type_right] using hw_sum
  have hrhs_zero : ∑ ab : α × β, (pX ab.1 * pY ab.2 - w ab) = 0 := by
    rw [Finset.sum_sub_distrib, hw_sum, Fintype.sum_prod_type]
    have hfact : ∑ a : α, ∑ b : β, pX a * pY b = (∑ a : α, pX a) * (∑ b : β, pY b) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfact, hsum_pX, hsum_pY]
    ring
  have htermX : ∑ ab : α × β, (-w ab * Real.log (pX ab.1)) = discreteEntropy pX := by
    rw [Fintype.sum_prod_type, discreteEntropy]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Real.negMulLog, neg_mul, pX, Finset.sum_neg_distrib, ← Finset.sum_mul]
  have htermY : ∑ ab : α × β, (-w ab * Real.log (pY ab.2)) = discreteEntropy pY := by
    rw [Fintype.sum_prod_type_right, discreteEntropy]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Real.negMulLog, neg_mul, pY, Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, htermX, htermY, hrhs_zero] at hsum_le
  change discreteEntropy w - discreteEntropy pX - discreteEntropy pY ≤ 0 at hsum_le
  linarith

end

end LocalFieldSelfAffine
