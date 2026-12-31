module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Estimate

/-! Restoring the radius on the stable sector is self-adjoint.
Thus the inverse can be taken on each fixed dual row instead of
on a moving letter test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Spherical (labels)
open Network.Flow.Cut (Combination)

variable [FiniteDimensional ℝ W]

theorem Sector.dual (h : Sector W p) (s : Data Q K Δ)
    (hB : 1 < B) (u v : Hall K Δ) :
    ⟪u,(h.undo s hB v).val⟫ = ⟪(h.undo s hB u).val,v⟫ := by
  have hv := Submodule.starProjection_eq_self_iff.mpr (h.undo s hB v).property
  have hu := Submodule.starProjection_eq_self_iff.mpr (h.undo s hB u).property
  have he : ⟪radial K Δ B (h.undo s hB u).val,(h.undo s hB v).val⟫ =
      ⟪(h.undo s hB u).val,radial K Δ B (h.undo s hB v).val⟫ :=
    flow_symm s.conformal s.bounded (Spherical.unit_inv hB) _ _
  rw [h.undo_spec,h.undo_spec,W.inner_starProjection_left_eq_right,hv,
    ← W.inner_starProjection_left_eq_right _ v,hu] at he
  exact he

variable {j : ℕ}

def Rows (e : W ≃ₗ[ℝ] (Fin j → ℝ)) (a : Fin j → Combination) : Prop :=
  ∀ z i, e z i = ⟪labels K Δ (a i),z.val⟫

omit [FiniteDimensional ℝ W] in
theorem rows_of_probe {a : Fin j → Combination} {e : W ≃ₗ[ℝ] (Fin j → ℝ)}
    (he : ∀ z, e z = Network.Flow.Cut.probe (labels K Δ ∘ a) z.val) : Rows e a := by
  intro z i
  rw [he]
  rfl

theorem Rows.undo {a : Fin j → Combination} {e : W ≃ₗ[ℝ] (Fin j → ℝ)}
    (he : Rows e a) (h : Sector W p) (s : Data Q K Δ)
    (hB : 1 < B) (v : Hall K Δ) (i : Fin j) :
    e (h.undo s hB v) i = ⟪(h.undo s hB (labels K Δ (a i))).val,v⟫ := by
  rw [he _ i,h.dual]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
