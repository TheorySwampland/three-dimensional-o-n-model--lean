module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Fixed

/-! Adjust the padded interior row by the exact endpoint ratio. Cancelling it recovers the original marked reading with no loss at the accumulated derivative. -/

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

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

open Calibration.High

variable {ι : Type} [Nonempty κ] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {o : F.Tables} {d : ℕ} {W : Transfer.Values} (g : Grade.Gain F o)
    (Z : F.Solvable ι T d o W) (hf : Fit F) (i : Fin F.ends.count) (j : Fin d)
    {ξ : ℝ → Table.Map F.Tone}

open Start.Contact (raw)

variable {G : Frame κ}


def correct (G : Frame κ) {C : ℝ} (hC : 0 < C) (h : C ≤ G.cost) :
    Table.Map Root →L[ℝ] Table.Map Root :=
  N.pull id (fun p => Reprice.endpoint C G.cost (padded G p)) measurable_id
    ((Reprice.measurable_endpoint C G.cost).comp (measurable_padded G))
    zero_le_one (fun _ => Reprice.endpoint_bound hC h _)

theorem funded_read (hξ : AnalyticAt ℝ ξ 0) (h₀ : ξ 0 = F.slice g.sheet a₀.width)
    (h₁ : G.ratio = F.ratio) (h₂ : g.a * F.cost ≤ G.cost) (h₃ : G.protect = F.protect) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ p : Root, Legal G.protect G.ratio.val p.2.2.2 →
      IsMark p.2.2 p.2.1 → ∀ b : Pair G,
      Transfer.price G true a₀ (padded G p) *
        correct G (mul_pos (one_pos.trans_le g.one) F.cost_pos) h₂ (high g Z i j hf a₀ ξ t) p =
        Transfer.amount g.a (inner G b p) *
          (Z.motor.side true i).form (raw F o a₀ (g.down ∘ ξ) t) (half F true p,j) := by
  let G₀ := {G with cost := g.a*F.cost, cost_pos := mul_pos (one_pos.trans_le g.one) F.cost_pos}
  filter_upwards [high_read (G := G₀) g Z hf i j hξ h₀ h₁ rfl h₃] with t ht p hw hm b
  have he : Transfer.price G true a₀ (padded G p) *
      Reprice.endpoint G₀.cost G.cost (padded G p) = Transfer.price G₀ true a₀ (padded G₀ p) :=
    Reprice.endpoint_load G.cost_pos G.ratio.val a₀.val _
  change _ * (Reprice.endpoint G₀.cost G.cost (padded G p) * high g Z i j hf a₀ ξ t p) = _
  rw [← mul_assoc,he]
  exact ht p hw hm b

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
