module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Folded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Price

/-! The physical projection acts on the unshifted measured row. Compose the entire projected row with the signed coordinate change before evaluating it on a tangent. -/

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


def output (s h : ℕ) (c : κ) (x y : X) :=
  ∑ a, C (B.spread (c,a)) * Lag.outer B G 0 h s x y a

omit [FiniteDimensional ℝ X] [NormedSpace ℝ X] [NormedAddCommGroup X] in
theorem output_coeff (he : F.ends = b.ends) (c : κ) :
    coeff k (output B G s h c x y) =
      ∑ a, B.spread (c,a) * folded b B G s h h x y k a := by
  simp only [output,map_sum,coeff_C_mul]
  exact sum_congr rfl fun a _ => congrArg (_ * ·) (Lag.Axis.outer_eq b B G he s 0 h x y k a)

variable {T : FormalMultilinearSeries ℝ X X}

theorem output_pull (h₀ : ∀ s, R s 0 = 0)
    (hg : ∀ p i, Arm.Graded (fun z => G (move t s) h (Lag.marks F 0 h p) z (u i))) (c : κ) :
    coeff k (Lag.pull u (Lag.Ordinary.argument R s t)
      (fun i z => output B G (move t s) h c z (u i)) x y) =
      ∑ a, B.spread (c,a) * column R (Lag.column u B G 0 h) t s k (fun _ => x) y a := by
  let f a i z := Lag.outer B G 0 h (move t s) z (u i) a
  let g a i z := C (B.spread (c,a)) * f a i z
  have hf a i : Arm.Graded (f a i) :=
    Lag.outer_graded B G 0 h (move t s) (u i) (fun p => hg p i) a
  have hg' a i : Arm.Graded (g a i) := (Arm.Graded.constant _).mul (hf a i)
  have ht := Lag.Ordinary.argument_zero h₀ s t
  unfold output
  rw [Lag.Panel.pull_sum u ht g hg',map_sum]
  refine sum_congr rfl fun a _ => ?_
  unfold g
  rw [Lag.Panel.pull_mul u ht _ (f a) (hf a),coeff_C_mul]
  exact congrArg (_ * ·) (pull u (P := Lag.column u B G 0 h) (a := a)
    (f := f a) (x := x) (y := y) (t := t) (s := s) (n := k) h₀
    (fun i _ _ => Lag.column_basis u B G i (fun p => hg p i) _ a)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
