module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Torus.Angular.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Canonical

/-! # Translation invariance of the finite canonical angular average -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus

open StatisticalMechanics PhaseDiagram
open Cylinder.High (Torus)

set_option maxHeartbeats 600000 in
/-- A horizontal translation of every angular record preserves the average. -/
theorem averageWith_reindex {n : ℕ} {L b d : ℕ+} (β : ℝ) (a : Flat.Section b d)
    (F : (Torus L b d → Angular.Bits n) → ℂ) :
    averageWith Angular.canonical β (Cylinder.High.box L b d) n
        (fun u => F (fun p => u (p.1, p.2 + a))) =
      averageWith Angular.canonical β (Cylinder.High.box L b d) n F := by
  let Q := Cylinder.High.box L b d
  let c : Torus L b d := (0, a)
  let e := Equiv.arrowCongr (Equiv.addLeft c).symm (Equiv.refl (Angular.Bits n))
  have he (u : Torus L b d → Angular.Bits n) (p : Torus L b d) :
      e u p = u (p.1, p.2 + a) := by
    change u (c + p) = _
    rw [add_comm c]
    rcases p with ⟨j, p⟩
    simp [c]
  have hw (u : Torus L b d → Angular.Bits n) :
      weightWith Angular.canonical β Q n (e u) = weightWith Angular.canonical β Q n u :=
    torusWeight_shift β Q c (Angular.canonical n ∘ u)
  unfold averageWith
  congr 2
  exact Fintype.sum_equiv e _ _ fun u => by
    rw [hw, show e u = (fun p => u (p.1, p.2 + a)) from funext (he u)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Torus
end
