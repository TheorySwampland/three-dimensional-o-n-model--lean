module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Raw.Facet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Configured

/-! Keep the geometric, price and station witnesses of a single model together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch.Raw

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {s r : ℝ}

open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing}

open Network.Flow.Mark (Book)

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Book κ}
    {η : Wide} {A Δ : ℝ}

structure Configured (M : Model F) (K : ℝ) (t : Spacing)
    (l : Grade.Gain F o) (book : Book κ) (η : Wide) (C A Δ : ℝ) : Prop where
  ready : Ready M K t
  size : K = 4*M.radius
  geometry : Arm.Geometry M K
  price : Arm.Conditions M (l.a*F.ratio.val^3)
  station : ∀ (p : Grade.Raw l book η C A Δ) {ι : Type} (u : ι → Space) (x : ι)
    (h : Anchor (u x)), ∃ L : Station M u x (sizeFee F book η C M),
      L.read = Mixed.Magnetic.Raw.localAt p h.pole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Patch.Raw
end
