module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Axis.Observable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Bound

/-! Keep the true charge at the observation depth and only change the radius of the marked template. The resulting row is folded before comparison with the transported column. -/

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

def folded (s j h : ℕ) (x y : X) (k : ℕ) (a : ι) : ℝ :=
  ∑ c, B.fold (a,c) * Lag.Axis.observable b G s j (Lag.Axis.scale F 0 h) c x y k

omit [FiniteDimensional ℝ X] [NormedSpace ℝ X] [NormedAddCommGroup X] in
theorem folded_eq (he : F.ends = b.ends) (a : ι) :
    folded b B G s j h x y k a = Lag.volume F 0 h * ∑ c, B.fold (a,c) *
      ∑ p, F.ends.left c p * coeff k (G s j (Lag.marks F 0 h p) x y) := by
  unfold folded
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [Lag.Axis.observable,← Lag.Axis.rear_eq F b he,Lag.Axis.volume_scale,mul_left_comm]

theorem discrepancy (he : F.ends = b.ends) (h₀ : ∀ s, R s 0 = 0)
    (hgrade : ∀ p i, Arm.Graded (fun z => G (move t s) h (Lag.marks F 0 h p) z (u i)))
    (hA : 0 ≤ A)
    (hp : ∀ p, let v := Lag.marks F 0 h p
      |Lag.volume F 0 h * (coeff k (G s j v x y) -
        coeff k (Lag.pull u (Lag.Ordinary.argument R s t)
          (fun i z => G (move t s) h v z (u i)) x y))| ≤ A) (a : ι) :
    |folded b B G s j h x y k a -
      column R (Lag.column u B G 0 h) t s k (fun _ => x) y a| ≤ Lag.Panel.expense B * A := by
  rw [folded_eq b B G he,measured u B G h₀ rfl hgrade,← mul_sub]
  simp only [← sum_sub_distrib,← mul_sub]
  exact Lag.Panel.outer_bound B _ _ a hA hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
