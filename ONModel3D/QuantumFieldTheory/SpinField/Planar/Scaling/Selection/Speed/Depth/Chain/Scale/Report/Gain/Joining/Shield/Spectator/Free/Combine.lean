module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Total

/-! Combine the corrected inner derivative with the original exterior, unmarked and inverse-matrix terms. -/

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

variable (G₀ : Grade.Gain F o) {ξ : ℝ → Table.Map F.Tone}
    (E : Local.Repricing F G G₀.a a₀ o g (G₀.down ∘ ξ) y)
    (hf : Fit F) (h₂ : G₀.a * F.cost ≤ G.cost) (h₃ : G.protect = F.protect)
    (hξ : AnalyticAt ℝ ξ 0) (h₀ : ξ 0 = F.slice G₀.sheet a₀.width)

include h hs hK hv hf h₂ h₃ hξ h₀

theorem funded_realizes : Realizes G u r a₀ G₀.a (all E Z v) := by
  have h₁ : G.ratio = F.ratio := by simp only [Frame.ratio,E.period,E.long]
  refine Realizes.sum (L := term E Z v) ?_
  intro b
  have ha : AnalyticAt ℝ (fun t => -(matrix E Z t b)) 0 :=
    ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Pair G => ℝ) b).analyticAt _).comp
      (matrix_analytic E Z))).neg
  have hh (j : Fin d) := (funded_inside (r := r) Z hs b G₀ hf (lift E.ends b.1) j hξ h₀ h₁ h₂ h₃).scale
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).analyticAt _).comp hv)
  exact (((outside_realizes E Z v h hs hK G₀.one hv b).add
    (Realizes.sum hh)).scale ha).add
      ((fixed_realizes E hs b).scale (link_analytic E Z v hv b))

end Actual

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
