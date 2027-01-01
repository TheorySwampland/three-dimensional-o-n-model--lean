module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Sound

/-! Every registered placement reads the corresponding component of the ordinary physical density. The statement is uniform over supports and all valid radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Physical

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {q q' : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Filter MeasureTheory
open Transfer (Values)
open Start.Contact (raw)
open scoped Topology

variable {o : F.Tables} {g : G.Tables} {a₀ : Wide}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c a₀ o g x y)

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (Z : F.Solvable ι T d o W)
    (v : ℝ → Fin d → ℝ) (hp : G.protect = F.protect)

local notation "W₀" => raw F o a₀ x
local notation "C₀" => Transfer.RealArc.column e Z v
local notation "D₀" => Transfer.RealArc.matrix e Z
local notation "R₀" => Transfer.RealArc.sampled (Transfer.RealArc.shrink Z) a₀ x

def localRead (e : Local.Repricing F G c a₀ o g x y) (Z : F.Solvable ι T d o W)
    (v : ℝ → Fin d → ℝ) (P : Flow.Family × Flow.Sphere) (t : ℝ) :=
  Transfer.localValue G T (raw F o a₀ x t) (raw F o a₀ x t) (Transfer.RealArc.column e Z v t) (Transfer.RealArc.matrix e Z t) (Transfer.RealArc.sampled (Transfer.RealArc.shrink Z) a₀ x t) P.1 P.2

include hp in
theorem location (h : Ample F T F.bound) (hf : Fit F) (hl : Slot.Placement F (1/3))
    (hi : Passage.SiteInput G T K u r X w q) :
    localRead e Z v (w,q) =ᶠ[𝓝 (0:ℝ)] fun t => ∑ j, v t j * Z.density.form (W₀ t) (w,q,j) := by
  filter_upwards [density e Z v hp] with t ht
  exact ht (w,q) (sound h hf hl e.period e.long hp hi)

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
