module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Chart

/-! In the local chart the mixed part and the picture are separately
registered. The column lives on the original support precisely when
its two local coordinates have these properties. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration (Model)
open Registration.Arm (Anchor)
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Mark (negative)
open Mark.Orbit (push polarity)
open Slot (Mass Local)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} {F F' : Frame κ} {M : Model F} {u a δ : ℝ} {η : Wide} {ρ : Spacing}
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ℕ} {i : Cell n} {T : Finset (Cell n)}
    (S : U →L[ℝ] Mass F' u) (P : Finset (Cell n) → N Graph →L[ℝ] U)

local notation "σ" => (1/(n:ℝ))
local notation "W" => Carrier.Common (Mass F' u)

open Reflected (project)

def Linked (M : Model F) (a δ : ℝ) (η : Wide) (ρ : Spacing) (i : Cell n)
    (v : Carrier.Common (Mass F' u)) :=
  Paired M a δ η i ρ v.1.1 v.1.2 ∧ project M Cell.center σ {i} v.2 = v.2

variable {v : Carrier.Common (Mass F' u)}

theorem Linked.total (hv : Linked M a δ η ρ i v) :
    project M Cell.center σ {i} (Carrier.total v) = Carrier.total v := by
  change project M Cell.center σ {i} (v.1.2 + v.2) = v.1.2 + v.2
  rw [map_add,hv.2]
  exact congrArg (· + v.2) hv.1.supported

theorem linked (hv : v ∈ compatible M a δ η ρ S P {i}) :
    Linked M a δ η ρ (Orientation.choose i) (toFace S P i v) :=
  ⟨single S P hv,supported_mixed S P hv⟩

theorem from_linked (hv : Linked M a δ η ρ (Orientation.choose i) v) :
    fromFace S P i v ∈ compatible M a δ η ρ S P {i} := by
  let y := fromFace S P i v
  have he : Linked M a δ η ρ (Orientation.choose i) (toFace S P i y) := by
    rw [show toFace S P i y = v from toFace_fromFace S P i v]
    exact hv
  refine enter_single S P ?_ he.1
  have ht := he.total
  rw [toFace_total,Reflected.side_project] at ht
  exact (Reflected.side i).injective ht

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
