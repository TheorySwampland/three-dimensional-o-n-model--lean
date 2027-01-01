module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Combination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Convert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Forward

/-! Read the two marked terms with an unchanged exterior. Only the derivative of the interior needs the lifted response. -/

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

def fixed (a₀ : Wide) (x : ℝ → Table.Map F.Tone) (o : F.Tables) (B : Pair G) : Reading :=
  fun t p V => raw F o a₀ x t (inner G B p) * V (outer G B p)

include e hs in
omit [Nonempty κ] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem fixed_realizes :
    Realizes G u r a₀ c (fixed a₀ x o B) := by
  let D := fun t => combine G B false a₀ c (scalar G B (Transfer.RealArc.sample G g a₀ y t)) (observe G B)
  refine ⟨D,combine_analytic G B false a₀ c
    (((scalar G B).analyticAt _).comp (sample_analytic e)) analyticAt_const,
    fun t => static_law hs B a₀ c _,?_⟩
  unfold Represents
  filter_upwards [sample_value e] with t ht X p hw hm ha f V hf
  exact combine_exact hs.fit hw hm hs.small ha (scalar_read hs.fit hs.templates hw hm B ht)
    (observe_read hs.fit hs.templates hw hm B hf)

def inside (a₀ : Wide) (x : ℝ → Table.Map F.Tone)
    (i : Fin F.ends.count) (j : Fin d) (B : Pair G) : Reading :=
  fun t p V => (Z.motor.side true i).form (raw F o a₀ x t) (half F true p,j) * V (outer G B p)

include hs in
theorem inside_realizes (G₀ : Grade.Gain F o) (hf : Fit F)
    (i : Fin F.ends.count) (j : Fin d) {ξ : ℝ → Table.Map F.Tone}
    (hξ : AnalyticAt ℝ ξ 0) (h₀ : ξ 0 = F.slice G₀.sheet a₀.width)
    (h₁ : G.ratio = F.ratio) (h₂ : G.cost = G₀.a * F.cost) (h₃ : G.protect = F.protect) :
    Realizes G u r a₀ G₀.a (inside Z a₀ (G₀.down ∘ ξ) i j B) := by
  let D := fun t => combine G B true a₀ G₀.a (high G₀ Z i j hf a₀ ξ t) (observe G B)
  refine ⟨D,combine_analytic G B true a₀ G₀.a (high_analytic G₀ Z hf i j hξ h₀) analyticAt_const,
    inner_law G₀ Z hf i j hs B a₀ ξ,?_⟩
  unfold Represents
  filter_upwards [high_read G₀ Z hf i j hξ h₀ h₁ h₂ h₃] with t ht X p hw hm ha f V hV
  exact combine_exact (j := true) hs.fit hw hm hs.small ha (ht p hw.1 hm B)
    (observe_read hs.fit hs.templates hw hm B hV)

end Actual

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
