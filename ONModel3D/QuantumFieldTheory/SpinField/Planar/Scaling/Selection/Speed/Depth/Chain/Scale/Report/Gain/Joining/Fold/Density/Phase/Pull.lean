module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Column

/-! Evaluate the signed pullback in a finite basis. A single application to the whole measured column preserves the volume factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open WordJet PowerSeries
open scoped Classical

variable {X I ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype I] [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))} (b : Module.Basis I ℝ X)
    {P : Family ℕ X (X →L[ℝ] (ι → ℝ))} {s n : ℕ} {t : ℤ} {x y : X} {a : ι}

theorem pull (h₀ : ∀ s, R s 0 = 0)
    {f : I → X → Direction}
    (h : ∀ i k z, P (move t s) k (fun _ => z) (b i) a = coeff k (f i z)) :
    column R P t s n (fun _ => x) y a =
      coeff n (Lag.pull b (Lag.Ordinary.argument R s t) f x y) := by
  let T := Lag.Ordinary.argument R s t
  rw [diagonal,Finset.sum_apply,Lag.pull,map_sum]
  simp_rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let z := T.derivSeries (n-j) (fun _ => x) y
  let L := (P (move t s)).comp T j (fun _ => x)
  change L z a = _
  conv_lhs => rw [← b.sum_repr z,map_sum,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  have he := Lag.Panel.projection T (Lag.Ordinary.argument_zero h₀ s t)
    (P (move t s)) (b i) a (h i) x j
  rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm,Lag.component_coeff]
  exact congrArg (· * b.repr z i) he.symm

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V)
    (G : ℕ → ℕ → List Signal.Mark → X → X → Direction)

theorem measured (h₀ : ∀ s, R s 0 = 0)
    {j : ℕ} (he : P (move t s) = Lag.column b B G 0 j (move t s))
    (h : ∀ k i, Arm.Graded (fun x => G (move t s) j (Lag.marks F 0 j k) x (b i))) :
    column R P t s n (fun _ => x) y a =
      Lag.volume F 0 j * ∑ c, B.fold (a,c) * ∑ k, F.ends.left c k *
        coeff n (Lag.pull b (Lag.Ordinary.argument R s t)
          (fun i z => G (move t s) j (Lag.marks F 0 j k) z (b i)) x y) := by
  have hp := pull b (P := P) (n := n) (x := x) (y := y) (a := a) (t := t) (s := s) h₀
    (f := fun i z => Lag.outer B G 0 j (move t s) z (b i) a) (by
      intro i k z
      rw [he]
      exact Lag.column_basis b B G i (fun u => h u i) z a)
  rw [hp,Lag.Panel.pull_outer b B G (Lag.Ordinary.argument_zero h₀ s t) _ _ _ h]
  simp only [coeff_C_mul,map_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
