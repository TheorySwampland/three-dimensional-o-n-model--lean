module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Measure

/-! A singleton second-stage assembly copies the input in the common real carrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Finset Real
open Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Spherical.Projection.Registration
open Spherical.Projection.Carrier
open Acceleration.Scalar
open scoped Classical

variable {κ I J E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ}
    (M : Model F) (z : I → Atlas.Space) (s : ℝ)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U) {b p D : ℝ}
    (k : ℕ) (site : J → Finset I) (t : Finset J)
    (hb : 1 ≤ b) (hp : 0 ≤ p) (hD : 1+‖S‖*‖P‖ ≤ D)

theorem individual (j : J) (ht : ({j} : Finset J).Nonempty)
    (x : ({j} : Finset J) → Common E) :
    gather M z s S P {j} site ht x = x ⟨j,mem_singleton_self _⟩ := by
  let : Subsingleton ↥({j} : Finset J) := ⟨fun a b => Subtype.ext
    ((mem_singleton.mp a.property).trans (mem_singleton.mp b.property).symm)⟩
  rw [Spherical.Projection.Carrier.gather,dite_eq_left (inferInstance : Subsingleton ↥({j} : Finset J))]
  exact congrArg x (Subsingleton.elim _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
