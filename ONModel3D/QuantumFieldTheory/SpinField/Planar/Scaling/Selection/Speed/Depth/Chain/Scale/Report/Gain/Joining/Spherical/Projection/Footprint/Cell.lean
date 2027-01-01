module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For each calibrated lattice level the same nominal price and
the same spacing contraction supply a physical family in every
cell without another change of units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} {F F' : Frame κ} {u s K C ε : ℝ}
    {v : Space} {ρ a : Spacing} {M : Model F}

variable {n : ℕ}

theorem site (h : Narrow M F' s a) (e : Price M F' C ε) (d : Arm.Geometry M K)
    (he : K = 4*M.radius) (hu : u < 1/2) (l : Patch.Mesh M K n) :
    Mount M F' u s a C ε (1/(n:ℝ)) (l.pitch d) := by
  have hk : 16 ≤ K := by linarith only [he,d.large]
  have hp : 0 < 1/(n:ℝ) := by have := l.pos; positivity
  refine ⟨h,e,hu,l.short,hp.le,?_,mul_le_mul_of_nonneg_right hk hp.le,l.lattice,?_⟩
  · linarith only [l.short,mul_le_mul_of_nonneg_right hk hp.le]
  change K*(1/(n:ℝ))/8 ≤ _
  have hr := M.radius_pos
  linarith only [congrArg (fun y => y*(1/(n:ℝ))) he,mul_pos hr hp]

variable {η : Wide} {δ : ℝ} {x y : Slot.Mass F' u}
    {hp : 0 ≤ F'.protect} {hs : s ≤ 1} {ha : a.val ≤ s}
    {ht : ∃ j : ℤ, a.val = F'.period^j}

open Atlas (Cell)

theorem cell_copy (h : Narrow M F' s a) (e : Price M F' C ε) (d : Arm.Geometry M K)
    (he : K = 4*M.radius) (hu : u < 1/2) (l : Patch.Mesh M K n)
    (hy : Micro.Paired η hp hs a ha ht C ε δ x y) (i : Cell n) :
    let Z := (site h e d he hu l).offer (Anchor.cell i) y
    Reads M (Anchor.cell i) (l.pitch d) η s a (1/(n:ℝ)) δ x Z ∧
    M.forget Cell.center (1/(n:ℝ)) {i} (M.restrict Cell.center (1/(n:ℝ)) {i} Z) = Z := by
  let r := site h e d he hu l
  exact ⟨r.reads hy (Anchor.cell i),r.supported (p := Cell.center) (i := i) hy (Anchor.cell i)⟩

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
