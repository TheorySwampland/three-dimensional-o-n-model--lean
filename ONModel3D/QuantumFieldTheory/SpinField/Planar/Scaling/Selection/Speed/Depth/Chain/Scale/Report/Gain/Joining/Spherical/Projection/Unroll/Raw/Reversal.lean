module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Reversal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Reflection

/-! Reverse both tests of the same signed sample without changing the exterior identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Critical (Spacing)
open Mixed (Graph)
open Atlas (Cell Space)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Space} {g : Graph}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

open Finset
open Letter.Period.Magnetic.Initial (Tested)
variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {η : Wide} {C A Δ H : ℝ} (p : Grade.Raw l book η C A Δ)
    (x : Cell (n*b)) (q : Patch.Station M Cell.center x H)
    (O : Graph)

local notation "z₀" => Anchor.cell x
local notation "V" => Mixed.Magnetic.Raw.globalAt p M

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Calibration.Symmetry.Cube (Coherent)

variable {O : Graph} {L T : Table.Map Graph}

include h in
theorem read_flip (he : F.ends = book.ends) (hc : Coherent book)
    (ho : Remote M n x.center O) (a : Reads M p x O L T) :
    Reads M p x.mirror O.mirror (reversed L) (reversed T) := by
  have hv (g : Graph) (hg : Tight M n x.center g.mirror) :
      V (Patch.union g.mirror O) = V (Patch.union g O.mirror) := by
    have hj := ho.joined h.scale.radius hg
    have ht := Mixed.Magnetic.Raw.globalAt_mirror_of_protected (m := M)
      h.ready.fit he hc p hj.safety hj.internal hj.small
    rw [Graph.mirror_union,Graph.mirror_mirror] at ht
    exact ht.symm
  constructor
  · intro g hg
    have ht := Reflected.cells hg
    rw [Finset.image_singleton,Cell.mirror_mirror] at ht
    rw [eval_reversed,Reflected.raw,a.input _ ht,hv g (tight_initial h ht)]
  intro g hg
  have ht := tight_mirror hg
  rw [Cell.center_mirror,Atlas.flip_twice] at ht
  rw [eval_reversed,Reflected.raw,a.output _ ht,hv g ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Raw
end
