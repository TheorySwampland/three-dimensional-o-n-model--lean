module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Even

/-! # Uniform Laplace, half-turn and separation estimates at mesh scale -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {H Hπ : Site → Ω → ℝ} {C D M ε : ℝ} {V W : Finset Site} {p r : Site → ℝ} {q : ℕ}

variable [IsProbabilityMeasure ν]

def rate (C : ℝ) : ℝ := (7^3 + 26 * 7^5) * C^2

theorem rate_nonneg (C : ℝ) : 0 ≤ rate C := by unfold rate; positivity

theorem Bounds.exp_scaled (h : Bounds ν H Hπ C) (hp : Weights p V q ε M) :
    (∫ ω, Real.exp (read H V p ω) ∂ν) ≤ Real.exp (rate C * ε^5 * M^2) := by
  refine (h.exp_read_le hp.nonneg).trans (Real.exp_le_exp.mpr ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left hp.squares_uniform (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hp.energy (sq_nonneg _))).trans_eq ?_
  unfold rate
  ring

theorem Bounds.even_scaled (h : Bounds ν H Hπ C) (hp : Weights p V q ε M) :
    (∫ ω, (read H V p ω + read Hπ V p ω)^2 ∂ν) ≤
      C * (26 * 7^4 * ε^4 * M^2 / q) :=
  (h.even_read_le hp.nonneg).trans (mul_le_mul_of_nonneg_left hp.energy_sq h.nonneg)

theorem Separated.exp_scaled {η N : ℝ}
    (hs : Separated ν H V W D) (h : Bounds ν H Hπ C)
    (hp : Weights p V q ε M) (hr : Weights r W q η N) :
    (∫ ω, Real.exp (read H V p ω + read H W r ω) ∂ν) ≤
      Real.exp (C^2 * (7^3 * ε^3 * M^2 / (q:ℝ)^2 + 7^3 * η^3 * N^2 / (q:ℝ)^2)) *
        (D * (∫ ω, Real.exp (read H V p ω) ∂ν) * ∫ ω, Real.exp (read H W r ω) ∂ν) := by
  refine (hs.exp_read_le h hp.nonneg hr.nonneg).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (add_le_add hp.squares hr.squares) (sq_nonneg _))) ?_)
  exact mul_nonneg (mul_nonneg hs.nonneg (integral_nonneg fun _ => (Real.exp_pos _).le))
    (integral_nonneg fun _ => (Real.exp_pos _).le)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
