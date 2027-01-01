module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Change

/-! Read the measured density along the original arc from the actual repriced opening. The same neighborhood works for every sound position. -/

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

include hp in
theorem density :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ P : Flow.Family × Flow.Sphere, SoundAt F T F.bound P →
      Transfer.localValue G T (W₀ t) (W₀ t) (C₀ t) (D₀ t) (R₀ t) P.1 P.2 =
        ∑ j, v t j * Z.density.form (W₀ t) (P.1,P.2,j) := by
  let S := Transfer.RealArc.atoms Z
  let D := Transfer.RealArc.dual Z
  let L := Transfer.RealArc.shrink Z
  filter_upwards [series S rfl e.first e.left,
    Transfer.RealArc.column_form e Z v,Transfer.RealArc.matrix_form e Z,
    Transfer.RealArc.sampled_form e L rfl] with t ht hc hd hl P hP
  have hC : C₀ t = fun i => column S (W₀ t) (v t) (Transfer.RealArc.lift e.ends i) := funext hc
  have hD : D₀ t = fun b =>
      D.form (W₀ t) (Transfer.RealArc.lift e.ends b.1,Transfer.RealArc.lift e.ends b.2) := funext hd
  rw [hC,hD,local_change e.period e.long hp e.ends]
  exact density_form S rfl (v t) D rfl ht hP _ L rfl hl

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
