module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Probe.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Unroll.Reversal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Probe

/-! Flip a pair of actual test functions by transporting their common
exterior functional. The distance to the excluded pole is preserved exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Unroll.Probe

open Network Network.Flow
open Registration
open Registration.Arm (Anchor)
open Critical (Spacing)
open Mixed (Graph)
open Mixed.Terminal (Same)
open Atlas (Cell Space)
open Letter.Period.Magnetic (N)
open Finset
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {K τ : ℝ}
    {t : Spacing} {n b m : ℕ} {v : Space} {g : Graph}
    (h : Patch.Link M K τ t n b m)

local notation "B" => F.ratio.val
local notation "ε" => (1/((n*b:ℕ):ℝ))
local notation "σ" => (1/(n:ℝ))

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {η : Wide} {C A Δ H : ℝ} (p : Grade.Raw l book η C A Δ)
    (x : Cell (n*b)) (q : Patch.Station M Cell.center x H)
    (w : Space) (Z : Mark.Space ℝ →ₗ[ℝ] ℝ)

local notation "z₀" => Anchor.cell x

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

open Calibration.Symmetry.Cube (Coherent)

theorem mirror {L T : Table.Map Graph} (he : F.ends = book.ends) (hc : Coherent book)
    (d : Admissible M p n x.center w Z) (a : Reads M p x w Z L T) :
    ∃ Z' : Mark.Space ℝ →ₗ[ℝ] ℝ,
      Admissible M p n x.mirror.center (Atlas.flip w) Z' ∧
      Reads M p x.mirror (Atlas.flip w) Z' (reversed L) (reversed T) := by
  obtain ⟨Z',ht,hz⟩ := Mixed.Magnetic.Raw.probe_mirror he hc p w Z d.test
  refine ⟨Z',⟨d.guard,(Atlas.flip_norm w).trans d.unit,?_,ht⟩,?_,?_⟩
  · rw [Cell.center_mirror,← Atlas.flip_neg,Atlas.flip_dist]
    exact d.room
  · intro g hg
    have hm := Reflected.cells hg
    rw [Finset.image_singleton,Cell.mirror_mirror] at hm
    rw [eval_reversed,Reflected.raw,a.input _ hm,hz]
  intro g hg
  have hm := tight_mirror hg
  rw [Cell.center_mirror,Atlas.flip_twice] at hm
  rw [eval_reversed,Reflected.raw,a.output _ hm,hz]

end Unroll.Probe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
