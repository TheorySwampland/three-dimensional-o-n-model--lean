module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Analytic

/-! Give the directional lift for the terminal depth, the two branches, and their paired matrix sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter
open scoped Classical Topology NNReal ENNReal

variable {V B E F G : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {δ : V → B} {f : V → ℝ → E} {g : V → ℝ → F}

open Network Network.Flow
open Acceleration.Start
open Acceleration.Start.Transfer

open MeasureTheory
open Letter.Period.Magnetic (N)

variable {κ : Type} {Φ : Frame κ} {c K : ℝ}
    (T : Tuning κ) (R : ℝ) (a : Wide) (hc : 1 ≤ c)
    {z : V → ℝ → Table.Map Flow.Family} {u : V → ℝ → Transfer.Vector Φ}
    {A : V → ℝ → Transfer.Dual Φ} {D : V → ℝ → Bool → Kernel}

theorem terminal {y : V → ℝ → Table.Map Words} (hy : Across δ y)
    (hu : Across δ u) (j : Bool) :
    Across δ (fun i t => Transfer.terminal Φ T R j hc (y i t) (u i t)) := by
  unfold Transfer.terminal
  refine Across.comp Across.fixed (Across.comp Across.fixed ?_)
  refine Across.sum Finset.univ fun k _ => ?_
  exact (hu.proj k).smul (Across.fixed.add
    (Across.times (hy.linear (N.pre (free Φ k) (measurable_free ..))) Across.fixed))

theorem branch (b : Pair Φ) (j k : Bool) (hd : ∀ l, Across δ (fun i t => D i t l))
    (hz : Across δ z) :
    Across δ (fun i t => Transfer.branch Φ j R a b (D i t) (z i t) k) := by
  cases k
  · exact Across.times (hz.linear (N.pre (Transfer.inner Φ b) (measurable_inner ..)))
      (Across.comp Across.fixed (hd j))
  exact Across.times (((hd true).apply hz).linear
    (N.pre (nextIn Φ a b) (measurable_nextIn ..))) Across.fixed

theorem split (j k : Bool) (hd : ∀ l, Across δ (fun i t => D i t l)) (hz : Across δ z)
    (ha : Across δ A) :
    Across δ (fun i t => Transfer.split Φ j R a k (D i t) (z i t) (A i t)) := by
  unfold Transfer.split
  refine (Across.comp Across.fixed (hd j)).sub (Across.sum Finset.univ fun b _ => ?_)
  exact (ha.proj b).smul (branch R a b j k hd hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end
