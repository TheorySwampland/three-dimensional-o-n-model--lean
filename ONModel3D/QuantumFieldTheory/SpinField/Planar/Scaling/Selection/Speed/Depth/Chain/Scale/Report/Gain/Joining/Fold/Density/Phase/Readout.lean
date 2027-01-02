module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Shift.Read

/-! Compare one physical rear component with the projected signed column. The projection accuracy is needed only at zero lag of the shifted visit. -/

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


open Relay.Trace.Shift (row)

theorem readout (he : F.ends = b.ends) (h₀ : ∀ s, R s 0 = 0)
    (hgrade : ∀ p i, Arm.Graded (fun z => G (move t s) h (Lag.marks F 0 h p) z (u i)))
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hp : ∀ p, let v := Lag.marks F 0 h p
      |Lag.volume F 0 h * (coeff k (G s j v x y) -
        coeff k (Lag.pull u (Lag.Ordinary.argument R s t)
          (fun i z => G (move t s) h v z (u i)) x y))| ≤ A)
    (c : κ)
    (hd : ∀ i q, q ≤ k → ∀ z, ‖z‖ ≤ 1 →
      |Lag.Axis.observable b G (move t s) h (Lag.Axis.scale F 0 h) c z (u i) q -
        ∑ a, B.spread (c,a)*folded b B G (move t s) h h z (u i) q a| ≤ D)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |Lag.Axis.observable b G s j (Lag.Axis.scale F 0 h) c x y k -
      ∑ a, B.spread (c,a)*column R (Lag.column u B G 0 h) t s k (fun _ => x) y a| ≤
        Relay.Trace.Shift.weight F * A + Lag.Panel.pullPrice u (Lag.Ordinary.argument R s t) k * D := by
  let f i z := row F G (move t s) h 0 h c z (u i)
  let g i z := output B G (move t s) h c z (u i)
  have hh := Lag.Panel.pull_difference u (Lag.Ordinary.argument R s t)
    (f := f) (g := g) (n := k) hD (by
      intro i q hq z hz
      unfold f g
      rw [Relay.Trace.Shift.coefficient he,output_coeff b B G he]
      exact hd i q hq z hz) hx hy
  rw [← Relay.Trace.Shift.coefficient he,← output_pull B G u h₀ hgrade]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (Relay.Trace.Shift.change u (E := G) (G := G) (z := c) hA
      (Lag.Ordinary.argument_zero h₀ s t) hgrade hp) hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
