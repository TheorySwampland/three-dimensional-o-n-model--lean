module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Root

/-! The corrected derivative operator is analytic and independent of the exterior width, so it obeys the same insertion law. -/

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
set_option maxHeartbeats 700000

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

include hs in
theorem funded_inside (G₀ : Grade.Gain F o) (hf : Fit F)
    (i : Fin F.ends.count) (j : Fin d) {ξ : ℝ → Table.Map F.Tone}
    (hξ : AnalyticAt ℝ ξ 0) (h₀ : ξ 0 = F.slice G₀.sheet a₀.width)
    (h₁ : G.ratio = F.ratio) (h₂ : G₀.a * F.cost ≤ G.cost) (h₃ : G.protect = F.protect) :
    Realizes G u r a₀ G₀.a (inside Z a₀ (G₀.down ∘ ξ) i j B) := by
  let U := correct G (mul_pos (one_pos.trans_le G₀.one) F.cost_pos) h₂
  let Y := fun t => U (high G₀ Z i j hf a₀ ξ t)
  have hi (t : ℝ) : Invariant (Y t) := fun _ _ _ _ => rfl
  have hy : AnalyticAt ℝ Y 0 :=
    (U.analyticAt _).comp (high_analytic G₀ Z hf i j hξ h₀)
  refine ⟨fun t => combine G B true a₀ G₀.a (Y t) (observe G B),
    combine_analytic G B true a₀ G₀.a hy analyticAt_const,
    fun t => product_law hs (hi t) (observe_normal G B) (observe_law hs B) true G₀.a,?_⟩
  unfold Represents
  filter_upwards [funded_read G₀ Z hf i j hξ h₀ h₁ h₂ h₃] with t ht X p hw hm ha f V hV
  exact combine_exact (j := true) hs.fit hw hm hs.small ha (ht p hw.1 hm B)
    (observe_read hs.fit hs.templates hw hm B hV)

end Actual

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
