module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Edges
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Refine

/-! Lift the entire derivative of an inner template before restricting its observation to marked spheres. Only the count of the inner part is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair price)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

open Calibration.High

variable {ι : Type} [Nonempty κ] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {o : F.Tables} {d : ℕ} {W : Transfer.Values} (g : Grade.Gain F o)
    (Z : F.Solvable ι T d o W) (hf : Fit F) (i : Fin F.ends.count) (j : Fin d)
    {ξ : ℝ → Table.Map F.Tone}

def locate (j : Fin d) (p : Root) : Motor.Site' d := ((p.2.2,j),p.2.1)

theorem measurable_locate (j : Fin d) : Measurable (locate j) :=
  ((measurable_snd.comp measurable_snd).prodMk measurable_const).prodMk
    (measurable_fst.comp measurable_snd)

def moved := (Z.motor.side true i).pull
  (fun p : Motor.Site' d => (Motor.half F true p,p.1.2)) (Motor.measurable_halfRow _)

include hf in
theorem lifted : g.Lift (moved Z i) (Grade.Gain.partAmount F true)
    {p | Grade.Gain.active F p} :=
  Grade.Gain.Lift.side_half (M := Z.motor) (g.density Z) hf i true

def side (hf : Fit F) : F.Quantity g.sheet (Motor.Site' d) :=
  (lifted g Z hf i).choose

theorem side_weight (p : Root) (a : Wide) :
    (side g Z i hf).weight.level a (locate j p) = Transfer.price F true a (padded F p) := by
  rw [side,(lifted g Z hf i).choose_spec.1]
  rfl

theorem side_form (p : Root) (V : Transfer.Values)
    (hw : Legal F.protect F.ratio.val p.2.2.2) (hm : IsMark p.2.2 p.2.1) :
    (side g Z i hf).form (Grade.boost g.a V) (locate j p) =
      g.a ^ Grade.total (padded F p) * (Z.motor.side true i).form V (half F true p,j) := by
  have h := (lifted g Z hf i).choose_spec.2 V (locate j p) ⟨hw,hm⟩
  have he : Grade.Gain.partAmount F true (locate j p) = Grade.total (padded F p) := by
    obtain ⟨a,ha⟩ := cut_at hf hw hm
    rw [padded,height_pad]
    exact Grade.amount_eq hf.one (Grade.Gain.large F) ha.inner_legal
  rw [he] at h
  exact h

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
