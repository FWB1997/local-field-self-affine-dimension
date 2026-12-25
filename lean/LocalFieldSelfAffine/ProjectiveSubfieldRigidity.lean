module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

namespace LocalFieldSelfAffine

@[expose] public section

open scoped Pointwise Matrix

/-- Theorem 1: Commutator of two homotheties (affine maps with nonzero scaling factors)
is a pure translation with exact shift `(1 - a⁻¹) * (1 - b⁻¹) * (c1 - c2)`. -/
theorem affine_commutator_pure_translation {K : Type*} [Field K]
    (a b c1 c2 y : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    let f : K → K := fun z => a * (z - c1) + c1
    let g : K → K := fun z => b * (z - c2) + c2
    let f_inv : K → K := fun z => a⁻¹ * (z - c1) + c1
    let g_inv : K → K := fun z => b⁻¹ * (z - c2) + c2
    f_inv (g_inv (f (g y))) = y + (1 - a⁻¹) * (1 - b⁻¹) * (c1 - c2) := by
  intro f g f_inv g_inv
  dsimp only [f, g, f_inv, g_inv]
  field_simp [ha, hb]
  ring

/-- Theorem 2: Möbius slope ratio and commutator factor with fixed denominator `s1`
for Step P2 Case 3. -/
theorem case3_commutator_mobius_factor {K : Type*} [Field K]
    (w1_v1 w1_v3 w3_v1 w3_v3 : K)
    (h11 : w1_v1 ≠ 0) (h13 : w1_v3 ≠ 0) (h31 : w3_v1 ≠ 0) (h33 : w3_v3 ≠ 0) :
    let s1 : K := w1_v3 / w1_v1
    let s3 : K := w3_v3 / w3_v1
    let α13 : K := (w3_v1 * w1_v3) / (w1_v1 * w3_v3)
    α13 = s1 / s3 ∧ 1 - α13⁻¹ = (s1 - s3) / s1 := by
  intro s1 s3 α13
  dsimp only [s1, s3, α13]
  constructor
  · field_simp [h11, h13, h31, h33]
  · field_simp [h11, h13, h31, h33]

/-- Theorem 3: Parallel translation formula for Step P2 Case 1. -/
theorem case1_parallel_translation_formula {K : Type*} [Field K]
    (w1_v w2_v w1_v' w2_v' w1z1 w1z2 w2z1 w2z2 c Δ y : K)
    (hw1 : w1_v ≠ 0) (hw2 : w2_v ≠ 0)
    (h1 : w1z1 - w1z2 = c * w1_v + Δ * w1_v')
    (h2 : w2z1 - w2z2 = c * w2_v + Δ * w2_v') :
    let α : K := w2_v / w1_v
    let T1 : K → K := fun z => α * (z - w1z1) + w2z1
    let T2_inv : K → K := fun z => α⁻¹ * (z - w2z2) + w1z2
    T2_inv (T1 y) = y + (w2_v' / w2_v - w1_v' / w1_v) * (w1_v * Δ) := by
  intro α T1 T2_inv
  have h1' : w1z1 = w1z2 + (c * w1_v + Δ * w1_v') := by
    rw [← h1]
    ring
  have h2' : w2z1 = w2z2 + (c * w2_v + Δ * w2_v') := by
    rw [← h2]
    ring
  dsimp only [T1, T2_inv, α]
  rw [h1', h2']
  field_simp [hw1, hw2]
  ring

/-- Theorem 4a: The multiplier subfield `{γ : K | ∀ x ∈ E, γ * x ∈ E}` of a finite-dimensional
`L`-subspace `E` of `K`. Multiplicative inverse closure follows from injectivity implying
surjectivity for `LinearMap.mulLeft` restricted to the finite-dimensional `L`-space `E`. -/
def multiplierSubfield (L K : Type*) [Field L] [Field K] [Algebra L K]
    (E : Submodule L K) [FiniteDimensional L E] : Subfield K where
  carrier := {γ : K | ∀ x ∈ E, γ * x ∈ E}
  zero_mem' := by
    intro x _
    simp
  one_mem' := by
    intro x hx
    simpa using hx
  add_mem' := by
    intro γ₁ γ₂ h₁ h₂ x hx
    rw [add_mul]
    exact E.add_mem (h₁ x hx) (h₂ x hx)
  neg_mem' := by
    intro γ hγ x hx
    rw [neg_mul]
    exact E.neg_mem (hγ x hx)
  mul_mem' := by
    intro γ₁ γ₂ h₁ h₂ x hx
    rw [mul_assoc]
    exact h₁ (γ₂ * x) (h₂ x hx)
  inv_mem' := by
    intro γ hγ x hx
    by_cases hγ0 : γ = 0
    · simp [hγ0, E.zero_mem]
    · let f : E →ₗ[L] E :=
        { toFun := fun v => ⟨γ * v.1, hγ v.1 v.2⟩
          map_add' := fun u v => by
            ext
            exact mul_add γ u.1 v.1
          map_smul' := fun l v => by
            ext
            simp only [Submodule.coe_smul_of_tower, RingHom.id_apply, Algebra.smul_def]
            ring }
      have hf_inj : Function.Injective f := by
        intro u v huv
        ext
        have hmul : γ * u.1 = γ * v.1 := congrArg Subtype.val huv
        exact mul_left_cancel₀ hγ0 hmul
      have hf_surj : Function.Surjective f :=
        LinearMap.injective_iff_surjective.mp hf_inj
      obtain ⟨⟨y, hy⟩, hfy⟩ := hf_surj ⟨x, hx⟩
      have hmul : γ * y = x := congrArg Subtype.val hfy
      have hinv : γ⁻¹ * x = y := by
        rw [← hmul, inv_mul_cancel_left₀ hγ0]
      rw [hinv]
      exact hy

@[simp]
theorem mem_multiplierSubfield {L K : Type*} [Field L] [Field K] [Algebra L K]
    (E : Submodule L K) [FiniteDimensional L E] {γ : K} :
    γ ∈ multiplierSubfield L K E ↔ ∀ x ∈ E, γ * x ∈ E :=
  Iff.rfl

/-- Theorem 4b: Every scalar from the base field `L` lies in `multiplierSubfield L K E`. -/
theorem algebraMap_mem_multiplierSubfield {L K : Type*} [Field L] [Field K] [Algebra L K]
    (E : Submodule L K) [FiniteDimensional L E] (l : L) :
    algebraMap L K l ∈ multiplierSubfield L K E := by
  intro x hx
  rw [← Algebra.smul_def]
  exact E.smul_mem l hx

/-- Theorem 4c: If `E` is a nonzero proper `L`-subspace of `K`, then its multiplier subfield is
a proper subfield of `K`. -/
theorem multiplierSubfield_ne_top {L K : Type*} [Field L] [Field K] [Algebra L K]
    (E : Submodule L K) [FiniteDimensional L E] (hE0 : E ≠ ⊥) (hEtop : E ≠ ⊤) :
    multiplierSubfield L K E ≠ ⊤ := by
  intro htop
  have hex_e : ∃ e ∈ E, e ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hE0
    rw [Submodule.eq_bot_iff]
    exact hall
  obtain ⟨e, heE, he0⟩ := hex_e
  have hex_x : ∃ x : K, x ∉ E := by
    by_contra hall
    push Not at hall
    apply hEtop
    rw [Submodule.eq_top_iff']
    exact hall
  obtain ⟨x, hxE⟩ := hex_x
  have hmem : x * e⁻¹ ∈ multiplierSubfield L K E := by
    rw [htop]
    trivial
  have hxe : (x * e⁻¹) * e ∈ E := hmem e heE
  rw [mul_assoc, inv_mul_cancel₀ he0, mul_one] at hxe
  exact hxE hxe

/-- Theorem 5a: Over a field `K` with a degree-2 subfield `F`, every proper `F`-subspace `E`
containing a nonzero element `e0` is the 1-dimensional `F`-line `e0 * F`. -/
theorem char2_subspace_eq_line {K : Type*} [Field K]
    (F : Subfield K) (hfin : Module.finrank F K = 2)
    (E : Submodule F K) (hEtop : E ≠ ⊤)
    {e0 : K} (he0 : e0 ∈ E) (he0_ne : e0 ≠ 0) :
    ∀ x ∈ E, ∃ f ∈ F, x = e0 * f := by
  have : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
  let L1 : Submodule F K := Submodule.span F {e0}
  have hL1_le : L1 ≤ E := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he0)
  have hL1_dim : Module.finrank F L1 = 1 := finrank_span_singleton he0_ne
  have hE_lt : Module.finrank F E < Module.finrank F K :=
    Submodule.finrank_lt hEtop
  have hL1_le_dim : Module.finrank F L1 ≤ Module.finrank F E :=
    Submodule.finrank_mono hL1_le
  have hdim_eq : Module.finrank F L1 = Module.finrank F E := by omega
  have hL1_eq : L1 = E := Submodule.eq_of_le_of_finrank_eq hL1_le hdim_eq
  intro x hx
  rw [← hL1_eq] at hx
  obtain ⟨f, rfl⟩ := Submodule.mem_span_singleton.mp hx
  refine ⟨(f : K), f.2, ?_⟩
  change (f : K) * e0 = e0 * (f : K)
  exact mul_comm (f : K) e0

/-- Theorem 5b: Diagonal conjugation entry descent by `diag(1, e0)`:
given `c / a = e0 * fc`, `(a * d - b * c) / a ^ 2 ∈ F`, and
`((a * d - b * c) / a ^ 2) * (b / a) * e0 ^ 2 = e0 * fb` (`fc, fb ∈ F`), the conjugated
entries `e0⁻¹ * (c / a)`, `e0 * (b / a)`, and `d / a` all lie in `F`. -/
theorem char2_diag_conjugation_entries {K : Type*} [Field K]
    (F : Subfield K) (a b c d e0 fc fb : K)
    (he0 : e0 ≠ 0) (ha : a ≠ 0) (hdet_ne : a * d - b * c ≠ 0)
    (hfc : fc ∈ F) (hfb : fb ∈ F)
    (hc : c / a = e0 * fc)
    (hdet : (a * d - b * c) / a ^ 2 ∈ F)
    (hb : ((a * d - b * c) / a ^ 2) * (b / a) * e0 ^ 2 = e0 * fb) :
    e0⁻¹ * (c / a) ∈ F ∧ e0 * (b / a) ∈ F ∧ d / a ∈ F := by
  have hc' : e0⁻¹ * (c / a) ∈ F := by
    rw [hc, inv_mul_cancel_left₀ he0]
    exact hfc
  have hD_ne : (a * d - b * c) / a ^ 2 ≠ 0 := div_ne_zero hdet_ne (pow_ne_zero 2 ha)
  have hb' : e0 * (b / a) ∈ F := by
    have heq : e0 * (b / a) = ((a * d - b * c) / a ^ 2)⁻¹ * fb := by
      have hmul : ((a * d - b * c) / a ^ 2) * (e0 * (b / a)) * e0 = fb * e0 := by
        calc
          ((a * d - b * c) / a ^ 2) * (e0 * (b / a)) * e0
              = ((a * d - b * c) / a ^ 2) * (b / a) * e0 ^ 2 := by ring
          _ = e0 * fb := hb
          _ = fb * e0 := mul_comm e0 fb
      have hmul' : ((a * d - b * c) / a ^ 2) * (e0 * (b / a)) = fb :=
        mul_right_cancel₀ he0 hmul
      rw [← hmul', inv_mul_cancel_left₀ hD_ne]
    rw [heq]
    exact F.mul_mem (F.inv_mem hdet) hfb
  have hd' : d / a ∈ F := by
    have heq : d / a = (a * d - b * c) / a ^ 2 + (e0 * (b / a)) * (e0⁻¹ * (c / a)) := by
      field_simp [ha, he0]
      ring
    rw [heq]
    exact F.add_mem hdet (F.mul_mem hb' hc')
  exact ⟨hc', hb', hd'⟩

/-- Theorem 5 (combined): Over a field `K` with `[K : F] = 2`, a proper `F`-subspace `E`
containing `e0 ≠ 0` is the line `e0 * F`, and whenever `c / a ∈ E`,
`(a * d - b * c) / a ^ 2 ∈ F`, and `((a * d - b * c) / a ^ 2) * (b / a) * e0 ^ 2 ∈ E`,
conjugation by `diag(1, e0)` puts `a⁻¹ • !![a, b; c, d]` into `M₂(F)`. -/
theorem char2_index_two_line_and_descent {K : Type*} [Field K]
    (F : Subfield K) (hfin : Module.finrank F K = 2)
    (E : Submodule F K) (hEtop : E ≠ ⊤)
    (a b c d e0 : K) (he0 : e0 ∈ E) (he0_ne : e0 ≠ 0)
    (ha : a ≠ 0) (hdet_ne : a * d - b * c ≠ 0)
    (hcE : c / a ∈ E)
    (hdet : (a * d - b * c) / a ^ 2 ∈ F)
    (hbE : ((a * d - b * c) / a ^ 2) * (b / a) * e0 ^ 2 ∈ E) :
    e0⁻¹ * (c / a) ∈ F ∧ e0 * (b / a) ∈ F ∧ d / a ∈ F := by
  have hline := char2_subspace_eq_line F hfin E hEtop he0 he0_ne
  obtain ⟨fc, hfc, hc⟩ := hline (c / a) hcE
  obtain ⟨fb, hfb, hb⟩ := hline (((a * d - b * c) / a ^ 2) * (b / a) * e0 ^ 2) hbE
  exact char2_diag_conjugation_entries F a b c d e0 fc fb he0_ne ha hdet_ne hfc hfb hc hdet hb

private lemma matrix_fin2_inv_mem_subfield {K : Type*} [Field K]
    (F : Subfield K) (B : Matrix (Fin 2) (Fin 2) K)
    (hB : ∀ i j, B i j ∈ F) :
    ∀ i j, B⁻¹ i j ∈ F := by
  have hdetF : B.det ∈ F := by
    rw [Matrix.det_fin_two]
    exact F.sub_mem (F.mul_mem (hB 0 0) (hB 1 1)) (F.mul_mem (hB 0 1) (hB 1 0))
  have hdetInvF : Ring.inverse B.det ∈ F := by
    rw [Ring.inverse_eq_inv']
    exact F.inv_mem hdetF
  intro i j
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  · exact F.mul_mem hdetInvF (hB 1 1)
  · exact F.mul_mem hdetInvF (F.neg_mem (hB 0 1))
  · exact F.mul_mem hdetInvF (F.neg_mem (hB 1 0))
  · exact F.mul_mem hdetInvF (hB 0 0)

private lemma matrix_fin2_mul_mem_subfield {K : Type*} [Field K]
    (F : Subfield K) (A B : Matrix (Fin 2) (Fin 2) K)
    (hA : ∀ i j, A i j ∈ F) (hB : ∀ i j, B i j ∈ F) :
    ∀ i j, (A * B) i j ∈ F := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact F.add_mem (F.mul_mem (hA i 0) (hB 0 j)) (F.mul_mem (hA i 1) (hB 1 j))

/-- Theorem 6a: Zero-entry recovery for the right-product `h * h1` (equivalently `h1ᵀ * hᵀ`).
For `h = !![0, b; c, d]` with `det h ≠ 0` and `h1 = !![a1, b1; c1, d1]` with `c1 ≠ 0`,
we have `(h * h1) 0 0 = (h1ᵀ * hᵀ) 0 0 = b * c1 ≠ 0`; and if `h1 = α1 • B1` and
`h * h1 = α2 • B2` with `B1, B2 ∈ GL₂(F)` and `α1 ≠ 0`, then
`h = (α2 * α1⁻¹) • (B2 * B1⁻¹)` where `B2 * B1⁻¹` has all entries in `F`. -/
theorem zero_entry_recovery_hh1 {K : Type*} [Field K]
    (F : Subfield K) (b c d a1 b1 c1 d1 α1 α2 : K)
    (B1 B2 : Matrix (Fin 2) (Fin 2) K)
    (hdet : (!![0, b; c, d] : Matrix (Fin 2) (Fin 2) K).det ≠ 0)
    (hc1 : c1 ≠ 0) (hα1 : α1 ≠ 0)
    (hB1 : ∀ i j, B1 i j ∈ F) (hB2 : ∀ i j, B2 i j ∈ F) (hB1det : B1.det ≠ 0)
    (hh1 : (!![a1, b1; c1, d1] : Matrix (Fin 2) (Fin 2) K) = α1 • B1)
    (hhh1 : (!![0, b; c, d] : Matrix (Fin 2) (Fin 2) K) * !![a1, b1; c1, d1] = α2 • B2) :
    let h : Matrix (Fin 2) (Fin 2) K := !![0, b; c, d]
    let h1 : Matrix (Fin 2) (Fin 2) K := !![a1, b1; c1, d1]
    (h * h1) 0 0 = b * c1 ∧ (h1ᵀ * hᵀ) 0 0 = b * c1 ∧ b * c1 ≠ 0 ∧
      h = (α2 * α1⁻¹) • (B2 * B1⁻¹) ∧ ∀ i j, (B2 * B1⁻¹) i j ∈ F := by
  intro h h1
  have hb_ne : b ≠ 0 := by
    intro hb0
    apply hdet
    simp [Matrix.det_fin_two, hb0]
  have h00 : (h * h1) 0 0 = b * c1 := by
    simp [h, h1, Matrix.mul_apply, Fin.sum_univ_two]
  have hT00 : (h1ᵀ * hᵀ) 0 0 = b * c1 := by
    rw [← Matrix.transpose_mul, Matrix.transpose_apply, h00]
  have hbc1 : b * c1 ≠ 0 := mul_ne_zero hb_ne hc1
  have hB1_mul_inv : B1 * B1⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B1 (isUnit_iff_ne_zero.mpr hB1det)
  have hh_eq : h = (α2 * α1⁻¹) • (B2 * B1⁻¹) := by
    have h1eq : h * (α1 • B1) = α2 • B2 := by
      simpa only [h, h1, hh1] using hhh1
    have h2eq : α1 • (h * B1) = α2 • B2 := by
      simpa only [Matrix.mul_smul] using h1eq
    have h3eq : h * B1 = (α2 * α1⁻¹) • B2 := by
      have h4 := congrArg (fun M => α1⁻¹ • M) h2eq
      rw [smul_smul, inv_mul_cancel₀ hα1, one_smul, smul_smul, mul_comm α1⁻¹ α2] at h4
      exact h4
    calc
      h = h * 1 := (Matrix.mul_one h).symm
      _ = h * (B1 * B1⁻¹) := by rw [hB1_mul_inv]
      _ = (h * B1) * B1⁻¹ := (Matrix.mul_assoc h B1 B1⁻¹).symm
      _ = ((α2 * α1⁻¹) • B2) * B1⁻¹ := by rw [h3eq]
      _ = (α2 * α1⁻¹) • (B2 * B1⁻¹) := Matrix.smul_mul _ _ _
  have hmem : ∀ i j, (B2 * B1⁻¹) i j ∈ F :=
    matrix_fin2_mul_mem_subfield F B2 B1⁻¹ hB2 (matrix_fin2_inv_mem_subfield F B1 hB1)
  exact ⟨h00, hT00, hbc1, hh_eq, hmem⟩

/-- Theorem 6b: Zero-entry recovery for the left-product `h1 * h` (equivalently `hᵀ * h1ᵀ`).
For `h = !![0, b; c, d]` with `det h ≠ 0` and `h1 = !![a1, b1; c1, d1]` with `b1 ≠ 0`,
we have `(h1 * h) 0 0 = (hᵀ * h1ᵀ) 0 0 = b1 * c ≠ 0`; and if `h1 = α1 • B1` and
`h1 * h = α2 • B2` with `B1, B2 ∈ GL₂(F)` and `α1 ≠ 0`, then
`h = (α2 * α1⁻¹) • (B1⁻¹ * B2)` where `B1⁻¹ * B2` has all entries in `F`. -/
theorem zero_entry_recovery_h1h {K : Type*} [Field K]
    (F : Subfield K) (b c d a1 b1 c1 d1 α1 α2 : K)
    (B1 B2 : Matrix (Fin 2) (Fin 2) K)
    (hdet : (!![0, b; c, d] : Matrix (Fin 2) (Fin 2) K).det ≠ 0)
    (hb1 : b1 ≠ 0) (hα1 : α1 ≠ 0)
    (hB1 : ∀ i j, B1 i j ∈ F) (hB2 : ∀ i j, B2 i j ∈ F) (hB1det : B1.det ≠ 0)
    (hh1 : (!![a1, b1; c1, d1] : Matrix (Fin 2) (Fin 2) K) = α1 • B1)
    (hh1h : (!![a1, b1; c1, d1] : Matrix (Fin 2) (Fin 2) K) * !![0, b; c, d] = α2 • B2) :
    let h : Matrix (Fin 2) (Fin 2) K := !![0, b; c, d]
    let h1 : Matrix (Fin 2) (Fin 2) K := !![a1, b1; c1, d1]
    (h1 * h) 0 0 = b1 * c ∧ (hᵀ * h1ᵀ) 0 0 = b1 * c ∧ b1 * c ≠ 0 ∧
      h = (α2 * α1⁻¹) • (B1⁻¹ * B2) ∧ ∀ i j, (B1⁻¹ * B2) i j ∈ F := by
  intro h h1
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hdet
    simp [Matrix.det_fin_two, hc0]
  have h00 : (h1 * h) 0 0 = b1 * c := by
    simp [h, h1, Matrix.mul_apply, Fin.sum_univ_two]
  have hT00 : (hᵀ * h1ᵀ) 0 0 = b1 * c := by
    rw [← Matrix.transpose_mul, Matrix.transpose_apply, h00]
  have hb1c : b1 * c ≠ 0 := mul_ne_zero hb1 hc_ne
  have hB1_inv_mul : B1⁻¹ * B1 = 1 :=
    Matrix.nonsing_inv_mul B1 (isUnit_iff_ne_zero.mpr hB1det)
  have hh_eq : h = (α2 * α1⁻¹) • (B1⁻¹ * B2) := by
    have h1eq : (α1 • B1) * h = α2 • B2 := by
      simpa only [h, h1, hh1] using hh1h
    have h2eq : α1 • (B1 * h) = α2 • B2 := by
      simpa only [Matrix.smul_mul] using h1eq
    have h3eq : B1 * h = (α2 * α1⁻¹) • B2 := by
      have h4 := congrArg (fun M => α1⁻¹ • M) h2eq
      rw [smul_smul, inv_mul_cancel₀ hα1, one_smul, smul_smul, mul_comm α1⁻¹ α2] at h4
      exact h4
    calc
      h = 1 * h := (Matrix.one_mul h).symm
      _ = (B1⁻¹ * B1) * h := by rw [hB1_inv_mul]
      _ = B1⁻¹ * (B1 * h) := Matrix.mul_assoc B1⁻¹ B1 h
      _ = B1⁻¹ * ((α2 * α1⁻¹) • B2) := by rw [h3eq]
      _ = (α2 * α1⁻¹) • (B1⁻¹ * B2) := Matrix.mul_smul _ _ _
  have hmem : ∀ i j, (B1⁻¹ * B2) i j ∈ F :=
    matrix_fin2_mul_mem_subfield F B1⁻¹ B2 (matrix_fin2_inv_mem_subfield F B1 hB1) hB2
  exact ⟨h00, hT00, hb1c, hh_eq, hmem⟩

/-- Theorem 7: Exact `α`-cancellation descent (Theorem C2 / Prop 4.3) in all characteristics.
If `W2 = β • W1` (`β ≠ 0`) and `α • !![a, b; c, d]` maps `W1 × W2` into `W1 × W2` with
`α ≠ 0` and `a ≠ 0`, then `β⁻¹ * (c / a)`, `β * (b / a)`, and `d / a` all lie in the
multiplier subfield `F = multiplierSubfield L K W1`. -/
theorem propC2_alpha_cancellation_descent {L K : Type*} [Field L] [Field K] [Algebra L K]
    (W1 W2 : Submodule L K) [FiniteDimensional L W1]
    (a b c d α β : K) (hβ : β ≠ 0) (hα : α ≠ 0) (ha : a ≠ 0)
    (hW2 : W2 = β • W1)
    (h1 : ∀ x ∈ W1, (α * a) * x ∈ W1 ∧ (α * c) * x ∈ W2)
    (h2 : ∀ y ∈ W2, (α * b) * y ∈ W1 ∧ (α * d) * y ∈ W2) :
    let F := multiplierSubfield L K W1
    β⁻¹ * (c / a) ∈ F ∧ β * (b / a) ∈ F ∧ d / a ∈ F := by
  intro F
  have hmem_W2 : ∀ {z : K}, z ∈ W2 → β⁻¹ * z ∈ W1 := by
    intro z hz
    rw [hW2, Submodule.mem_smul_pointwise_iff_exists] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    simpa [inv_mul_cancel_left₀ hβ] using hx
  have hmul_W2 : ∀ {x : K}, x ∈ W1 → β * x ∈ W2 := by
    intro x hx
    rw [hW2, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨x, hx, rfl⟩
  have hαa : α * a ∈ F := fun x hx => (h1 x hx).1
  have hαa_inv : (α * a)⁻¹ ∈ F := F.inv_mem hαa
  have hβc : β⁻¹ * (α * c) ∈ F := by
    intro x hx
    have hz : β⁻¹ * ((α * c) * x) ∈ W1 := hmem_W2 (h1 x hx).2
    simpa [mul_assoc] using hz
  have hβb : (α * b) * β ∈ F := by
    intro x hx
    have hz : (α * b) * (β * x) ∈ W1 := (h2 (β * x) (hmul_W2 hx)).1
    simpa [mul_assoc] using hz
  have hαd : α * d ∈ F := by
    intro x hx
    have hz : β⁻¹ * ((α * d) * (β * x)) ∈ W1 := hmem_W2 (h2 (β * x) (hmul_W2 hx)).2
    have heq : β⁻¹ * ((α * d) * (β * x)) = (α * d) * x := by
      field_simp [hβ]
    rwa [heq] at hz
  refine ⟨?_, ?_, ?_⟩
  · have heq : β⁻¹ * (c / a) = (β⁻¹ * (α * c)) * (α * a)⁻¹ := by
      field_simp [hα, ha, hβ]
    rw [heq]
    exact F.mul_mem hβc hαa_inv
  · have heq : β * (b / a) = ((α * b) * β) * (α * a)⁻¹ := by
      field_simp [hα, ha]
    rw [heq]
    exact F.mul_mem hβb hαa_inv
  · have heq : d / a = (α * d) * (α * a)⁻¹ := by
      field_simp [hα, ha]
    rw [heq]
    exact F.mul_mem hαd hαa_inv

/-- Theorem 8: Algebraic evaluation and derivative check `Q'(1) = 1` for the Hensel quadratic
`Q(Y) = Y^2 - Y + δ` over any commutative ring. -/
theorem hensel_quadratic_derivative_check {R : Type*} [CommRing R] (δ : R) :
    let Q : Polynomial R := Polynomial.C δ - Polynomial.X + Polynomial.X ^ 2
    Q.eval 0 = δ ∧ Q.eval 1 = δ ∧ Q.derivative.eval 0 = -1 ∧ Q.derivative.eval 1 = 1 := by
  intro Q
  have hQ : Q = Polynomial.C δ - Polynomial.X + Polynomial.X ^ 2 := rfl
  have hderiv : Q.derivative = -1 + Polynomial.C (2 : R) * Polynomial.X := by
    rw [hQ]
    simp [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hQ]
    simp
  · rw [hQ]
    simp
  · rw [hderiv]
    simp
  · rw [hderiv]
    simp
    ring

end

end LocalFieldSelfAffine
