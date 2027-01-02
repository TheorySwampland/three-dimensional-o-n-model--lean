module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Window.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Project.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Comparison
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Match the folded physical column to the actual depth at every retained delay, including the two ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Delay

open Filter Asymptotics Finset Meet Network Selection.Path Selection.Path.Series
open Real (exp)
open scoped Classical Topology

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {w J : ℕ → ℝ} {b D M s k j : ℕ}
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

def original (w J : ℕ → ℝ) (K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ)))
    (stride s : ℕ) (x y : X) (i : ℕ) (c : ι) (q : ℕ) :=
  rawColumn w J K (i*stride) s q (fun _ => x) y c

open Lag.Axis (fee)
open WordJet

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Flow.Wide)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Family ℕ X (Meet.Resolvent.Sequence (X × (E →L[ℝ] ℝ))))
    (p : Family ℕ X (Table.Map F.Tone))
    (U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) (d : ℕ → ℕ)

variable {Ω : Type} [Fintype Ω] {S : System Ω κ}
    {β R₀ : ℝ} {Z : Ω → Direction} {n : ℕ} {Y : Lag.Band.Field κ}

local notation "j₀" => depth w D s

theorem original_bound (x y : X) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hd : exp (-1*j₀) ≤ w s^M) (hc : Window.Close w J K b F.long k M D s)
    (hv : Compared S β R₀ Z n j₀ k F Y) (hm : 2*depth w b s ≤ n)
    (h : ∀ i q c, K i j₀ s q (fun _ => x) y c = ∑ a, B.fold (c,a)*Y j₀ i a q)
    (i : ℕ) (hi : i ≤ 2*depth w b s) (c : ι) (q : ℕ) (hq : q ≤ k) :
    |(∑ a, B.fold (c,a) * value S β R₀ Z n i a q) -
      original w J K F.long s x y i c q| ≤ (fee B+1)*w s^M := by
  have ha := hc.apply x y hx hy hi hq c
  rw [h] at ha
  exact Project.perturb B c (fun a => value S β R₀ Z n i a q) (fun a => Y j₀ (i*F.long) a q) _
    ((Real.exp_pos _).le.trans hd) (fun a => (hv.delay (hi.trans hm) a hq).trans hd) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Delay
end
