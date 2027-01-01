module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Graded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Sample

/-! Read the lifted derivative at the selected sphere, at the original narrow width on the high arc. -/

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

def observation (g : Grade.Gain F o) (j : Fin d) (a₀ : Wide) :
    Table.Map (Wide × Motor.Site' d) →L[ℝ] Table.Map Root :=
  N.pull (fun p => (a₀,locate j p)) (fun p => Reprice.scalar g.a (padded F p))
    (measurable_const.prodMk (measurable_locate j))
    ((Reprice.measurable_scalar g.a).comp (measurable_padded F))
    zero_le_one (fun _ => Reprice.bounded g.one _)

def high (hf : Fit F) (a₀ : Wide) (ξ : ℝ → Table.Map F.Tone) (t : ℝ) :=
  observation g j a₀ ((side g Z i hf).map (F.put g.sheet a₀.width (ξ t)))

theorem high_analytic (hξ : AnalyticAt ℝ ξ 0) (h₀ : ξ 0 = F.slice g.sheet a₀.width) :
    AnalyticAt ℝ (high g Z i j hf a₀ ξ) 0 :=
  ((observation g j a₀).analyticAt _).comp
    ((side g Z i hf).analytic.comp_of_eq ((Slot.put_analytic g.sheet a₀ _).comp hξ)
      (by rw [h₀,F.put_slice]))

omit [Nonempty κ] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem raw_down (a₀ : Wide) (ξ : ℝ → Table.Map F.Tone) (t : ℝ) :
    raw F g.sheet a₀ ξ t = Grade.boost g.a (raw F o a₀ (g.down ∘ ξ) t) := by
  unfold Start.Contact.raw
  rw [Function.comp_apply,← g.down_put,Grade.value_discount,g.recover]

theorem price_identity (hξ : AnalyticAt ℝ ξ 0) (h₀ : ξ 0 = F.slice g.sheet a₀.width) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ p : Root, Legal F.protect F.ratio.val p.2.2.2 →
      IsMark p.2.2 p.2.1 → Transfer.price F true a₀ (padded F p) * high g Z i j hf a₀ ξ t p =
        Reprice.scalar g.a (padded F p) * (g.a ^ Grade.total (padded F p) *
          (Z.motor.side true i).form (raw F o a₀ (g.down ∘ ξ) t) (half F true p,j)) := by
  have ht := hξ.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [((Slot.put_limit g.sheet a₀).comp ht).eventually (side g Z i hf).eval]
    with t he p hw hm
  have hy := he a₀ (locate j p)
  rw [side_weight] at hy
  have hh := side_form g Z hf i j p (raw F o a₀ (g.down ∘ ξ) t) hw hm
  rw [← raw_down] at hh
  change _ * (Reprice.scalar g.a (padded F p) *
    (side g Z i hf).map (F.put g.sheet a₀.width (ξ t)) (a₀,locate j p)) = _
  rw [mul_left_comm,mul_comm (Transfer.price ..)]
  exact congrArg (_ * ·) (hy.trans hh)

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
