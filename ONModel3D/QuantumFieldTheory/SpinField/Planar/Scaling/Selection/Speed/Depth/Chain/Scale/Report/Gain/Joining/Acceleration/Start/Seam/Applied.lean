module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Transport

/-! Use one scalar system and velocity for volume and contact shell, at the same evaluation point as the retained interior. -/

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

def region (a₀ : Wide) (x : ℝ → Table.Map F.Tone) (T : Tuning κ)
    (B : Pair G) (d : ℝ → Transfer.Vector G) (A : ℝ → Transfer.Dual G)
    (L : ℝ → Table.Map ℕ) (o : F.Tables) : Reading :=
  fun t p V => Opposite.response G T B (raw F o a₀ x t) V (d t) (A t) (L t) p

include h hs hc hv in
omit [Nonempty κ] in
theorem region_realizes :
    Realizes G u r a₀ c (region a₀ x T B (column e Z v) (matrix e Z)
      (sampled (shrink Z) a₀ x) o) := by
  let D := fun t => Opposite.opposite G T B a₀ c (Transfer.RealArc.sample G g a₀ y t) (localKernel e Z hc v K t)
  refine ⟨D,Opposite.analytic G T B a₀ c (sample_analytic e) (local_analytic e Z hc v K hv),
    fun t => Opposite.law h hs hc a₀ B _ _ _ _,?_⟩
  unfold Represents
  filter_upwards [sample_value e] with t ht X p hw hm ha f V hf
  exact Opposite.read h hs hw hm ha B hc ht hf _ _ _

def halo (a₀ : Wide) (x : ℝ → Table.Map F.Tone) (T : Tuning κ)
    (B : Pair G) (l : Tip.Leg G B) (d : ℝ → Transfer.Vector G) (A : ℝ → Transfer.Dual G)
    (L Y : ℝ → Table.Map ℕ) (o : F.Tables) : Reading :=
  fun t p V => raw F o a₀ x t (inner G B p) * Transfer.Shell.raw G T (raw F o a₀ x t)
    V (d t) (A t) (L t) (Y t) (Tip.location B l p)

include h hs hc hv hK in
theorem halo_realizes :
    Realizes G u r a₀ c (halo a₀ x T B l (column e Z v) (matrix e Z)
      (sampled (shrink Z) a₀ x) (sampled (shell Z) a₀ x) o) := by
  let D := fun t => Tip.touched B l a₀ c (Transfer.RealArc.sample G g a₀ y t) (shellKernel e Z hK hc v t)
  refine ⟨D,Tip.touched_analytic B l a₀ c (sample_analytic e) (shell_analytic e Z hK hc v hv),
    fun t => Tip.touched_law hs B l c _ (shell_law e Z hK hc v h hs t),?_⟩
  unfold Represents
  filter_upwards [sample_value e] with t ht X p hw hm ha f V hf
  have hi := (support hs.fit hw hm hs.templates B).2
  exact Tip.touched_value hs hw hm ha B l ht
    (Transfer.Shell.recover (p := Tip.location B l p) h hs hK hc hi (Tip.point B l p) ha ht hf _ _ _ _)

end Actual

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
