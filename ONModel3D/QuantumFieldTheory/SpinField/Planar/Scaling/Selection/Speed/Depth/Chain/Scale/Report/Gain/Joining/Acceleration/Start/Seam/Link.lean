module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Exterior

/-! The change of the inverse pairing is read from the same motor and the same marginal direction as the cap terms. -/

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

namespace Actual

open Transfer (Values)
open Transfer.RealArc
open Start.Contact (Setup raw drive)

variable {G : Frame κ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c a₀ o g x y)

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (Z : F.Solvable ι T d o W)
    (v : ℝ → Fin d → ℝ) (h : Ample G T K) (hs : Setup G T u)
    (hK : 0 ≤ K) (hc : 1 ≤ c) (hv : AnalyticAt ℝ v 0)
    (B : Pair G) (l : Tip.Leg G B)

def link (t : ℝ) := ∑ j, v t j *
  sampled Z.motor.linkRow a₀ x t ((lift e.ends B.1,lift e.ends B.2),j)

include hv in
theorem link_analytic : AnalyticAt ℝ (link e Z v B) 0 := by
  unfold link
  refine Finset.analyticAt_fun_sum _ fun j _ => ?_
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).analyticAt _).comp hv).mul
    (((Table.eval ((lift e.ends B.1,lift e.ends B.2),j)).analyticAt _).comp
      (sampled_analytic e Z.motor.linkRow))

theorem link_value :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ B : Pair G, link e Z v B t =
      ∑ j, v t j * Z.motor.linkRow.form (raw F o a₀ x t)
        ((lift e.ends B.1,lift e.ends B.2),j) := by
  filter_upwards [sampled_form e Z.motor.linkRow rfl] with t ht b
  exact Finset.sum_congr rfl fun j _ => congrArg (v t j * ·) (ht _)

def term : Reading :=
  fun t p V =>
    -(matrix e Z t B) * (outside e Z v B t p V +
      ∑ j, v t j * inside Z a₀ x (lift e.ends B.1) j B t p V) +
      link e Z v B t * fixed a₀ x o B t p V

def all : Reading :=
  fun t p V => ∑ b : Pair G, term e Z v b t p V

end Actual

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
