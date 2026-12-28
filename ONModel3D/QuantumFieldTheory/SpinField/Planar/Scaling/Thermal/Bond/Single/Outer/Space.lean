module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

/-! The closed span of exterior magnetic observations is
taken inside the actual field law. Finite linear combinations
are again a single bounded exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {r B : ℝ} {v w : Magnetic Q} {F : Test}

def raw (Q : FieldLaw 2) (r : ℝ) : Submodule ℝ (Magnetic Q) where
  carrier := {x | ∃ Y : Test, Outside r Y ∧ probe Q Y = x}
  zero_mem' := ⟨0,fun _ _ _ => rfl,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨X,hX,rfl⟩ ⟨Y,hY,rfl⟩
    refine ⟨X+Y,?_,map_add (BoundedContinuousFunction.toLp 2 Q.toMeasure ℝ) X Y⟩
    intro ω η he
    change X ω + Y ω = X η + Y η
    rw [hX _ _ he,hY _ _ he]
  smul_mem' := by
    rintro a _ ⟨X,hX,rfl⟩
    refine ⟨a • X,?_,map_smul (BoundedContinuousFunction.toLp 2 Q.toMeasure ℝ) a X⟩
    intro ω η he
    change a • X ω = a • X η
    rw [hX _ _ he]

def space (Q : FieldLaw 2) (r : ℝ) := (raw Q r).topologicalClosure

theorem closed (Q : FieldLaw 2) (r : ℝ) : IsClosed (space Q r : Set (Magnetic Q)) :=
  Submodule.isClosed_topologicalClosure _

instance (Q : FieldLaw 2) (r : ℝ) : CompleteSpace (space Q r) :=
  (closed Q r).completeSpace_coe

theorem mem (hF : Outside r F) : probe Q F ∈ space Q r :=
  Submodule.le_topologicalClosure (raw Q r) ⟨F,hF,rfl⟩

def predict (r : ℝ) (v : Magnetic Q) := (space Q r).starProjection v

theorem predict_mem (r : ℝ) (v : Magnetic Q) : predict r v ∈ space Q r :=
  (space Q r).starProjection_apply_mem v

theorem inner (hw : w ∈ space Q r) : ⟪predict r v,w⟫_ℝ = ⟪v,w⟫_ℝ := by
  have h := Submodule.inner_left_of_mem_orthogonal hw
    ((space Q r).sub_starProjection_mem_orthogonal v)
  rw [inner_sub_left] at h
  exact (sub_eq_zero.mp h).symm

theorem test (h : Tested v r B) (hw : w ∈ space Q r) : ⟪v,w⟫_ℝ ≤ B * ‖w‖ := by
  have hh : IsClosed {y : Magnetic Q | ⟪v,y⟫_ℝ ≤ B * ‖y‖} :=
    isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
  refine closure_minimal (s := (raw Q r : Set (Magnetic Q))) ?_ hh hw
  rintro _ ⟨Y,hY,rfl⟩
  exact h Y hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
