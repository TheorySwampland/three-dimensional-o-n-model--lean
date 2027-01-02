module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Levels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Radius
import Mathlib.Tactic.Positivity

/-! Replace the entire recent convolution at once. Both signed time and volume are those of the actual exterior and the lower insertion is tested against its physical component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Flow.Mark (Book)
open WordJet
open scoped Classical Topology

variable {X ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


open Critical PowerSeries
open Relay.Era (value recent arm)
open Relay.Era.Middle (Priced Approximation)
open Real (exp)
variable {l : Filter ℕ} {w : ℕ → ℝ} {b : Book κ} {B : F.Solvable ι N r o V}
    {G : ℕ → ℕ → List Signal.Mark → X → X → Direction}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {P : Family ℕ X (X →L[ℝ] (ι → ℝ))}

open Relay.Era.Middle (allowance phase)

variable {s k M j : ℕ} {H L : ℝ}

set_option maxHeartbeats 2000000 in
theorem approximation (data : B.PeriodData) (hw : 0 ≤ w s)
    (hc : w s^(M+1) + exp (cost F H L * window w s)*w s^demand F H L M ≤ w s^M)
    (hl : Levels b B G R P data s j k (w s^demand F H L M)) :
    Ready w b B G R P H L k M s j := by
  intro x hx y hy Ω _ S β r₀ O X₀ Y n m v ρ χ σ J hρ hr hm hv he hp hs hb hu q hq
  have hδ := pow_nonneg hw (demand F H L M)
  have hA : 0 ≤ allowance H (window w s)*exp (4*σ*J) := by unfold allowance; positivity
  have ht (i : ℕ) (hi : i < m) (c : κ) (u : ℕ) (hu : u ≤ q) :
      |value S β r₀.val X₀ n (i+1) c u - spread B R P s v x y (i+1) c u| ≤
        w s^demand F H L M := by
    have hi' : i+1 ≤ n := by omega
    have hd := Relay.Era.Middle.phase (hp.delayed hv) ((Nat.cast_le.mpr (show i+1 ≤ m from hi)).trans hp.length)
    have hz := hl x hx y hy S β r₀ X₀ n v he i hi' u (hu.trans hq) hd
      (fun c => hs _ (show n-(i+1) < n by omega) c u (hu.trans hq))
    exact hz.1.spread c
  have hv₀ := replace hm hρ hr hA hδ (hb q hq) ht
  refine (abs_sub_le _ _ _).trans ((add_le_add (hu q hq) ?_).trans hc)
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul_of_nonneg_left hv₀ (abs_nonneg _)).trans (price hp hr hv hδ hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
