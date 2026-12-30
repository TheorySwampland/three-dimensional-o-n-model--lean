module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Ultra.Table
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-! The unitary span supplies simultaneous action of a local operator
and its adjoint on arbitrary finite lists of vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter Equator.Loop.Time.Light
open scoped ComplexStarModule Topology

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] {U : Ultrafilter ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space U E} {A : VonNeumannAlgebra H}
    {D : ∀ i, VonNeumannAlgebra (E i)}

def familyOperator (U : Ultrafilter ι) :
    Ultra.operators E →ₗ[ℂ] (Ultra.Space U E →L[ℂ] Ultra.Space U E) where
  toFun := Ultra.operator U
  map_add' X Y := by
    refine Ultra.operator_ext U fun x => ?_
    rw [_root_.add_apply,Ultra.operator_vector,Ultra.operator_vector,
      Ultra.operator_vector,← map_add]
    rfl
  map_smul' c X := by
    refine Ultra.operator_ext U fun x => ?_
    rw [RingHom.id_apply,_root_.smul_apply,Ultra.operator_vector,Ultra.operator_vector,← map_smul]
    rfl

variable {α : Type*}

def realized (J : H →ₗᵢ[ℂ] Ultra.Space U E) (D : ∀ i, VonNeumannAlgebra (E i)) (x : α → H) :
    Submodule ℂ (H →L[ℂ] H) where
  carrier := {a | ∃ X : Ultra.operators E, (∀ i, X.val i ∈ D i) ∧ ∀ j,
    familyOperator U X (J (x j)) = J (a (x j)) ∧
      star (familyOperator U X) (J (x j)) = J (star a (x j))}
  zero_mem' := by
    refine ⟨0,fun i => zero_mem (D i),fun j => ?_⟩
    simp
  add_mem' := by
    rintro a b ⟨X,hX,h⟩ ⟨Y,hY,k⟩
    refine ⟨X+Y,fun i => add_mem (hX i) (hY i),fun j => ?_⟩
    simp only [map_add,star_add,_root_.add_apply,(h j).1,(k j).1,(h j).2,(k j).2,and_self]
  smul_mem' := by
    rintro c a ⟨X,hX,h⟩
    refine ⟨c • X,fun i => (D i).toStarSubalgebra.smul_mem (hX i) _,fun j => ?_⟩
    simp only [map_smul,star_smul,_root_.smul_apply,(h j).1,(h j).2,and_self]

variable [Fintype α] [DecidableEq α] [Nonempty α]

theorem Local.acts {n : ι → ℕ} (hn : Tendsto n U atTop) (h : Local J A D) (x : α → H)
    {a : H →L[ℂ] H} (ha : a ∈ A) :
    ∃ X : Ultra.operators E, (∀ i, X.val i ∈ D i) ∧ ∀ j,
      Ultra.operator U X (J (x j)) = J (a (x j)) ∧
        star (Ultra.operator U X) (J (x j)) = J (star a (x j)) := by
  have hclosed : IsClosed (A.toStarSubalgebra : Set (H →L[ℂ] H)) := by
    rw [VonNeumannAlgebra.coe_toStarSubalgebra,← A.centralizer_centralizer]
    exact Set.isClosed_centralizer _
  let B := StarSubalgebra.cstarAlgebra A.toStarSubalgebra (h_closed := hclosed)
  have hu : Submodule.span ℂ (unitary A.toStarSubalgebra : Set A.toStarSubalgebra) ≤
      (realized J D x).comap A.toStarSubalgebra.subtype.toLinearMap := by
    apply Submodule.span_le.mpr
    intro b hb
    let u : unitary (H →L[ℂ] H) := ⟨b.val,Unitary.map_mem A.toStarSubalgebra.subtype hb⟩
    obtain ⟨v,hv,he⟩ := h.unitary_both hn (u := u) b.property x
    exact ⟨unitaryFamily v,hv,he⟩
  have hmem : (⟨a,ha⟩ : A.toStarSubalgebra) ∈
      Submodule.span ℂ (unitary A.toStarSubalgebra : Set A.toStarSubalgebra) := by
    rw [@CStarAlgebra.span_unitary (↥A.toStarSubalgebra) B]
    trivial
  exact hu hmem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
