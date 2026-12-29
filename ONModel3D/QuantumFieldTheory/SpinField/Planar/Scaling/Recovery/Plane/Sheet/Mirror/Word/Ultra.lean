module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Travel

/-! Coefficients with moving smoothed endpoints in the true-plane ultraproduct. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Word

open Filter MeasureTheory
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light
open Plane (family step step_norm wholePower)
open scoped Topology ComplexInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

set_option maxHeartbeats 900000 in
/-- The finite-row coefficient converges to the matrix element of the
ultraproduct actions, with spatial moves commuting past the endpoint smoothing. -/
theorem coefficient_limit (hν : IsFreeBoundaryState betaChi ν) (U : Ultrafilter ℕ)
    (i : Fin 2) (b : Bool) (p q : ℕ → ℕ) (L T : Ultra.operators (family ν))
    (l r u : ℕ → ℕ) (ξ η : Ultra.sections (family ν)) :
    Tendsto (fun n => Gap.coefficient (step hν) (L.val n) (T.val n) (l n) (r n) (u n)
      ((Cone.Position.travel hν i b p ξ).val n) ((Cone.Position.travel hν i b q η).val n)) U
      (𝓝 ⟪Cone.Ray.move hν U i b p (Cone.Ray.smooth hν U l (Ultra.vector U ξ)),
        Ultra.operator U L (Cone.Ray.smooth hν U r (Ultra.operator U T
          (Cone.Ray.move hν U i b q (Cone.Ray.smooth hν U u (Ultra.vector U η)))))⟫) := by
  let heat (k : ℕ → ℕ) : Ultra.operators (family ν) := wholePower (step hν) (step_norm hν) k
  have heat_vector (k : ℕ → ℕ) (z : Ultra.sections (family ν)) :
      Ultra.vector U (Ultra.act (heat k) z) = Cone.Ray.smooth hν U k (Ultra.vector U z) :=
    (Ultra.operator_vector U (heat k) z).symm
  have moved_heat (d k : ℕ → ℕ) (z : Ultra.sections (family ν)) :
      Ultra.vector U (Ultra.act (heat k) (Cone.Position.travel hν i b d z)) =
        Cone.Ray.move hν U i b d (Cone.Ray.smooth hν U k (Ultra.vector U z)) := by
    rw [heat_vector, ← Cone.Position.move_vector]
    exact congrArg (fun S : Cone.Ray.Ambient ν U →L[ℂ] Cone.Ray.Ambient ν U => S (Ultra.vector U z))
      (Cone.Ray.move_smooth hν U i b d k).eq.symm
  let left := Ultra.act (heat l) (Cone.Position.travel hν i b p ξ)
  let right := Ultra.act L (Ultra.act (heat r) (Ultra.act T
    (Ultra.act (heat u) (Cone.Position.travel hν i b q η))))
  have hright : Ultra.vector U right =
      Ultra.operator U L (Cone.Ray.smooth hν U r (Ultra.operator U T
        (Cone.Ray.move hν U i b q (Cone.Ray.smooth hν U u (Ultra.vector U η))))) := by
    dsimp only [right]
    rw [← Ultra.operator_vector U L, heat_vector, ← Ultra.operator_vector U T, moved_heat]
  have h := Ultra.inner_vector U left right
  rw [hright, show Ultra.vector U left = _ from moved_heat p l ξ] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Word
end
