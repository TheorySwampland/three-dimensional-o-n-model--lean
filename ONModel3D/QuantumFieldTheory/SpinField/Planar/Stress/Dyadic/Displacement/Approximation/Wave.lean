module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Approximation.Sine
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Approximation

/-!
# From bounded waves to magnetic polynomials
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Approximation

variable {m : ℕ}

open StatisticalMechanics.FixedCenter.Large.Window (Wave)

theorem Fit.sum {ι : Type} (S : Finset ι) (f : ι → Values m → ℝ)
    (hf : ∀ i ∈ S, Fit (f i)) : Fit (fun y => ∑ i ∈ S, f i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Fit.const (m := m) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

def aff (c : ℝ) (w : Values m) : Poly m :=
  (∑ i, MvPolynomial.C (w i) * MvPolynomial.X i) + MvPolynomial.C c

theorem eval_aff (c : ℝ) (w y : Values m) :
    MvPolynomial.eval y (aff c w) = (∑ i, w i * y i) + c := by
  simp only [aff, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

theorem fit_cos (c : ℝ) (w : Values m) :
    Fit (fun y : Values m => Real.cos ((∑ i, w i * y i) + c)) := by
  have h (y : Values m) :
      |MvPolynomial.eval y (aff (c + Real.pi/2) w)| ≤
        |c + Real.pi/2| + (∑ i, |w i|) * ‖y‖ := by
    rw [eval_aff, add_comm |c + Real.pi/2|, Finset.sum_mul]
    refine (abs_add_le ..).trans (add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)) le_rfl)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i) (abs_nonneg _)
  simpa only [eval_aff, ← add_assoc, Real.sin_add_pi_div_two] using fit_sine _ h

theorem fit_wave (w : Wave (Fin m)) (R : ℝ) :
    Fit (fun y : Values m => w.value (fun i => y i / R)) := by
  unfold Wave.value
  refine Fit.sum _ (fun j y => w.coeff j * Real.cos (w.angle j (fun i => y i / R))) ?_
  intro j _
  have he (y : Values m) : w.angle j (fun i => y i / R) =
      (∑ i, (w.freq j i / R) * y i) + w.phase j := by
    unfold Wave.angle
    refine congrArg (· + w.phase j) (Finset.sum_congr rfl fun i _ => ?_)
    ring
  simp_rw [he]
  exact (Fit.const _).mul (fit_cos (w.phase j) (fun i => w.freq j i / R))
    (fun _ => le_rfl) (fun _ => Real.abs_cos_le_one _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Approximation
end
