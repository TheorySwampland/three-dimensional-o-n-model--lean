module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Place.Fan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Step
import Mathlib.Tactic.FieldSimp

/-! Instantiate the geometry at a mode assignment of the actual
magnetic report. A common margin works for every distinguished site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Network.Flow Finset
open Letter.Period.Magnetic.Report
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Frame κ} {m M N : ℕ} {u Δ σ : ℝ} (S : Step F u Δ σ m A Θ)

def fan (b : Bands F m M N u) (hu : 1/3 ≤ u)
    (he : S.r + (tile F m M).val*u ≤ u)
    (s : Active m S.r) (j : Fin s.val.card → Mode A) (k : Fin s.val.card) :
    Fan F m M N s.val.card u where
  b := b
  grading := S.grading
  positive := hu
  small := S.region.small
  k := k
  x i := center (site s.val i)
  depth := S.depth s j
  separation _ _ h := Region.scale_gap s.val (fun i => grow (j i)) S.grading h
  edge i := (S.layout s j).inside i
  root_edge := (add_le_add (mem_filter.mp
    ((mem_powerset.mp s.property) (site_mem s.val k))).2 le_rfl).trans he

theorem reserve (b : Bands F m M N u) :
    (tile F m M).val = (F.ratio.val^(N-M))⁻¹ := by
  have hp : 0 < F.ratio.val := F.ratio.property
  change F.ratio.val^M / (width m:ℝ) = _
  have he : F.ratio.val^N = F.ratio.val^M * F.ratio.val^(N-M) := by
    rw [← pow_add,Nat.add_sub_of_le b.terminal.le]
  rw [b.width_eq,he]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
