module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Family

/-! The schedule for the pure signed insertion family follows
the moving Taylor center at every physical parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network Network.Flow
open Start.Local (Coefficients)
open Start.Local.Coefficients (Values)

open Support (Fiber)
open Precision.Seed (Bare)
open Precision.Seed.Bare (Rooted)
open Precision.Count (Connected)
open Letter.Period.Magnetic (N)
open Start.Local (Row)
open scoped Classical
variable {κ ι : Type} {F : Frame κ} {u r H C B K t c δ : ℝ} {η θ : Wide}
    {X : Finset Site}
set_option maxHeartbeats 160000

open Acceleration.Euclidean (Program Schedule)
open Precision.Seed.Bare.Rooted (discounted)
variable {U T b M : ℝ} {f : ℝ → Values F} {s : ℝ≥0}
    (h : η.val < θ.val) (p : Start.Local.Placement F (r*(1/2+δ)) r U T b)
    (hc : 1 ≤ c) (d : Center f M s) (C L : ℝ) (hH : 0 ≤ H)


def program (C L : ℝ) (hH : 0 ≤ H) (I : ι → ℝ → Rooted F (r*(1/2+δ)) r H η θ B) (i₀ : ι) :
    Program F r H δ η θ C where
  base := (I i₀ 0).system C L hH
  index := ι
  path i t := (I i t).system C L hH
  bound _ _ := rfl

def schedule (C L : ℝ) (hH : 0 ≤ H) (I : ι → ℝ → Rooted F (r*(1/2+δ)) r H η θ B) (i₀ : ι)
    (P : ι → ℕ → Rooted F (r*(1/2+δ)) r H η θ B) (a : ℝ)
    (ha : ∀ᶠ t in 𝓝 (0:ℝ), ‖a*t‖ < 1 ∧ ∀ i, Runs (P i) (I i t) (a*t)) :
    Schedule (program C L hH I i₀) where
  scale := a
  piece i X hX k := ((P i k).system C L hH).insertion X hX
  track := ha.mono fun _ ht => ⟨ht.1,fun i _ hX => (ht.2 i).project C L hH hX⟩

def pure : Program F r H δ η θ C :=
  program C L hH (fun (_ : Unit) t => discounted h p hc (d.values t) H) ()

def pure_schedule : Schedule (pure h p hc d C L hH) :=
  schedule C L hH (fun (_ : Unit) t => discounted h p hc (d.values t) H) ()
    (fun _ k => discounted h p hc (d.pieces k) H) d.scale
    ((runs h p hc d H).mono fun _ ht => ⟨ht.1,fun _ => ht.2⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
