module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Projection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use one insertion measurement for both outputs. Its change of cutoff, projection error, and return to the actual measurement depth are paid independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Flow.Mark (Book)
open WordJet PowerSeries
open scoped Classical Topology

variable {X I ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (b : Book κ) (B : F.Solvable ι N r o V)
    (G : ℕ → ℕ → List Signal.Mark → X → X → Direction)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    (u : Module.Basis I ℝ X) {s h j k : ℕ} {t : ℤ} {x y : X} {A : ℝ}


open Lag.Panel (expense pullPrice)
open Relay.Era.Project (spreadCost)

def factor := (expense B + 1) + (Relay.Trace.Shift.weight F + 1 + spreadCost B)

theorem compare (he : F.ends = b.ends) (h₀ : ∀ s, R s 0 = 0)
    (hu : ∀ i, ‖u i‖ ≤ 1)
    (hgrade : ∀ p i, Arm.Graded (fun z => G (move t s) h (Lag.marks F 0 h p) z (u i)))
    (hA : 0 ≤ A)
    (hp : ∀ p, let v := Lag.marks F 0 h p
      |Lag.volume F 0 h * (coeff k (G s j v x y) -
        coeff k (Lag.pull u (Lag.Ordinary.argument R s t)
          (fun i z => G (move t s) h v z (u i)) x y))| ≤ A)
    (hd : ∃ e ≥ (0:ℝ), pullPrice u (Lag.Ordinary.argument R s t) k*e ≤ A ∧
      Projected b B G k (move t s) h e)
    {P : Family ℕ X (X →L[ℝ] (ι → ℝ))}
    (hf : ∃ e ≥ (0:ℝ), pullPrice u (Lag.Ordinary.argument R s t) k*e ≤ A ∧
      ∀ q ≤ k, ‖Lag.column u B G 0 h (move t s) q - P (move t s) q‖ ≤ e)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    Estimate B (fun c => Lag.Axis.observable b G s j (Lag.Axis.scale F 0 h) c x y k)
      (column R P t s k (fun _ => x) y) (factor B * A) := by
  obtain ⟨e,he₀,he₁,he₂⟩ := hf
  obtain ⟨d,hd₀,hd₁,hd₂⟩ := hd
  have ht (a : ι) :=
    (transport u (P := Lag.column u B G 0 h) (Q := P) hu h₀ he₀ he₂ hx hy a).trans he₁
  have hE := Lag.Panel.expense_nonneg B
  have hW : 0 ≤ Relay.Trace.Shift.weight F := by unfold Relay.Trace.Shift.weight; positivity
  have hS := Relay.Era.Project.spread_nonneg B
  refine ⟨fun a => ?_,fun c => ?_⟩
  · have hb := discrepancy b B G u he h₀ hgrade hA hp a
    refine (abs_sub_le _ _ _).trans ((add_le_add hb (ht a)).trans ?_)
    rw [factor,add_mul,add_mul (expense B),one_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hr := readout b B G u he h₀ hgrade hA hd₀ hp c
    (fun i q hq z hz => hd₂ q hq z hz _ (hu i) c) hx hy
  refine (abs_sub_le _ _ _).trans ((add_le_add (hr.trans (add_le_add le_rfl hd₁))
    (expand B ht c)).trans ?_)
  rw [factor,add_mul,add_mul (Relay.Trace.Shift.weight F + 1),add_mul (Relay.Trace.Shift.weight F),one_mul]
  exact le_add_of_nonneg_left (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
