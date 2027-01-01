module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Pool
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Reflection

/-! Reflect the two scalar tests and the exterior graph together.
No symmetry of an individual template in just one local chart is
required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll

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
    {η : Wide} {C A Δ H : ℝ} (p : Grade.Sample l book η C A Δ)
    (x : Cell (n*b)) (q : Patch.Station M Cell.center x H)
    (O : Graph)

local notation "z₀" => Anchor.cell x
local notation "V" => Mixed.Magnetic.globalAt p M

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Calibration.Symmetry.Cube (Coherent)

def reversed (L : Table.Map Graph) := N.pre Graph.mirror Graph.measurable_mirror L

theorem eval_reversed (y : N Graph) (L : Table.Map Graph) :
    N.eval _ y (reversed L) = N.eval _ (Reflected.reflect y) L := rfl

variable {O : Graph} {L T : Table.Map Graph}

omit [Fintype κ] in
theorem tight_mirror {v : Space} (hg : Tight M n v g) :
    Tight M n (Atlas.flip v) g.mirror := Reflected.valid hg

include h in
theorem read_flip (he : F.ends = book.ends) (hc : Coherent book)
    (ho : Remote M n x.center O) (a : Reads M p x O L T) :
    Reads M p x.mirror O.mirror (reversed L) (reversed T) := by
  have hv (g : Graph) (hg : Tight M n x.center g.mirror) :
      V (Patch.union g.mirror O) = V (Patch.union g O.mirror) := by
    have hj := ho.joined h.scale.radius hg
    have ht := Mixed.Magnetic.globalAt_mirror_of_protected (m := M)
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

end Unroll

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
