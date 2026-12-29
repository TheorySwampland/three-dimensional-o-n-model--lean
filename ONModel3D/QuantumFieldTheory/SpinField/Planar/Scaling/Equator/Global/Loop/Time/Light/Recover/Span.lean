module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Action
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-! # Finite vector actions from the unitary span -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Filter Matrix
open scoped ComplexStarModule Matrix.Norms.L2Operator

variable {ι : Type*} {I : ι → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def rowSeq (K : ι → Type*) [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (X : ∀ i, Matrix (I i) (I i) ℂ) {C : ℝ} (hX : ∀ i, ‖X i‖ ≤ C) :
    Ultra.operators (fun i => Wave.Space (I i) (K i)) :=
  ⟨fun i => Wave.rows (K i) (X i), C, fun i => (Wave.norm_right _).trans (hX i)⟩

variable {K : ι → Type*} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]

private def rowOperator (U : Ultrafilter ι) :
    Ultra.sections (fun i => Matrix (I i) (I i) ℂ) →ₗ[ℂ]
      (Ultra.Space U (fun i => Wave.Space (I i) (K i)) →L[ℂ]
        Ultra.Space U (fun i => Wave.Space (I i) (K i))) where
  toFun X := Ultra.operator U (rowSeq K X.val X.property.choose_spec)
  map_add' X Y := by
    apply Ultra.operator_ext U
    intro x
    rw [_root_.add_apply, Ultra.operator_vector, Ultra.operator_vector,
      Ultra.operator_vector, ← map_add]
    apply congrArg (Ultra.vector U)
    apply Subtype.ext
    funext i
    change Wave.rows (K i) (X.val i + Y.val i) (x.val i) =
      Wave.rows (K i) (X.val i) (x.val i) + Wave.rows (K i) (Y.val i) (x.val i)
    simp only [Wave.rows, add_kronecker, map_add, _root_.add_apply]
  map_smul' c X := by
    apply Ultra.operator_ext U
    intro x
    rw [RingHom.id_apply, _root_.smul_apply, Ultra.operator_vector,
      Ultra.operator_vector, ← map_smul]
    apply congrArg (Ultra.vector U)
    apply Subtype.ext
    funext i
    change Wave.rows (K i) (c • X.val i) (x.val i) = c • Wave.rows (K i) (X.val i) (x.val i)
    simp only [Wave.rows, smul_kronecker, map_smul, _root_.smul_apply]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : Ultrafilter ι) (V : H →ₗᵢ[ℂ] Ultra.Space U (fun i => Wave.Space (I i) (K i)))

def Acts (a : H →L[ℂ] H) (s : Finset H) : Prop :=
  ∃ X : ∀ i, Matrix (I i) (I i) ℂ, ∃ C : ℝ, ∃ hX : ∀ i, ‖X i‖ ≤ C,
    ∀ x ∈ s, Ultra.operator U (rowSeq K X hX) (V x) = V (a x) ∧
      star (Ultra.operator U (rowSeq K X hX)) (V x) = V (star a x)

private theorem acts_iff {a : H →L[ℂ] H} {s : Finset H} :
    Acts U V a s ↔ ∃ X : Ultra.sections (fun i => Matrix (I i) (I i) ℂ), ∀ x ∈ s,
      rowOperator (K := K) U X (V x) = V (a x) ∧
        star (rowOperator (K := K) U X) (V x) = V (star a x) := by
  constructor
  · rintro ⟨X, C, hX, h⟩
    exact ⟨⟨X, C, hX⟩, h⟩
  · rintro ⟨X, h⟩
    obtain ⟨C, hX⟩ := X.property
    exact ⟨X.val, C, hX, h⟩

theorem acts_of_unitary {A : VonNeumannAlgebra H} (s : Finset H)
    (h : ∀ a ∈ A, a ∈ unitary (H →L[ℂ] H) → Acts U V a s) : ∀ a ∈ A, Acts U V a s := by
  let S : Submodule ℂ (H →L[ℂ] H) :=
    { carrier := {a | Acts U V a s}
      zero_mem' := by
        apply (acts_iff U V).2
        refine ⟨0, fun x _ => ?_⟩
        simp
      add_mem' := by
        intro a b ha hb
        obtain ⟨X, hX⟩ := (acts_iff U V).1 ha
        obtain ⟨Y, hY⟩ := (acts_iff U V).1 hb
        apply (acts_iff U V).2
        refine ⟨X + Y, fun x hx => ?_⟩
        simp only [map_add, star_add, _root_.add_apply,
          (hX x hx).1, (hY x hx).1, (hX x hx).2, (hY x hx).2, and_self]
      smul_mem' := by
        intro c a ha
        obtain ⟨X, hX⟩ := (acts_iff U V).1 ha
        apply (acts_iff U V).2
        refine ⟨c • X, fun x hx => ?_⟩
        simp only [map_smul, star_smul, _root_.smul_apply,
          (hX x hx).1, (hX x hx).2, and_self] }
  have hclosed : IsClosed (A.toStarSubalgebra : Set (H →L[ℂ] H)) := by
    rw [VonNeumannAlgebra.coe_toStarSubalgebra, ← A.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  let localAlgebra := StarSubalgebra.cstarAlgebra A.toStarSubalgebra (h_closed := hclosed)
  have hspan : Submodule.span ℂ (unitary A.toStarSubalgebra : Set A.toStarSubalgebra) ≤
      S.comap A.toStarSubalgebra.subtype.toLinearMap := by
    apply Submodule.span_le.mpr
    intro a ha
    exact h a a.property (Unitary.map_mem A.toStarSubalgebra.subtype ha)
  intro a ha
  have hmem : (⟨a, ha⟩ : A.toStarSubalgebra) ∈
      Submodule.span ℂ (unitary A.toStarSubalgebra : Set A.toStarSubalgebra) := by
    rw [@CStarAlgebra.span_unitary (↥A.toStarSubalgebra) localAlgebra]
    trivial
  exact hspan hmem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
