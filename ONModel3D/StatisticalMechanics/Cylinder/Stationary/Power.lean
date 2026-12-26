module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Law

/-! Every positive-time transfer kernel is real and strictly positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory FixedCenter FixedCenter.Large
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

theorem power_aux (N L : ℕ+) (β : ℝ) (n : ℕ) (x y : Layer N L) :
    let z := Large.Cylinder.power (Vacuum.law N L) (Vacuum.K N L β) n (x,y)
    (z.re : ℂ) = z ∧ 0 < z.re := by
  induction n generalizing x y with
  | zero => exact ⟨rfl, Vacuum.kernel_pos β x y⟩
  | succ n ih =>
    let A := Large.Cylinder.power (Vacuum.law N L) (Vacuum.K N L β) n
    let f (s : Layer N L) := kernel β x s * (A (s,y)).re
    have hc : Continuous f :=
      ((Vacuum.continuous_kernel β).comp (continuous_const.prodMk continuous_id)).mul
        (Complex.continuous_re.comp (A.continuous.comp (continuous_id.prodMk continuous_const)))
    have hp (s) : 0 < f s := mul_pos (Vacuum.kernel_pos _ _ _) (ih s y).2
    have hh : Large.Cylinder.power (Vacuum.law N L) (Vacuum.K N L β) (n+1) (x,y) =
        ((∫ s, f s ∂Vacuum.law N L : ℝ) : ℂ) := by
      rw [Large.Cylinder.power_succ, Large.Cylinder.comp_apply, ← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only [f, A]
      rw [Complex.ofReal_mul, (ih s y).1]
      rfl
    have := Vacuum.full N L
    dsimp only
    rw [hh, Complex.ofReal_re]
    exact ⟨rfl, integral_pos_of_integrable_nonneg_ne_zero hc
      (Charge.integrable_of_continuous _ hc) (fun s => (hp s).le) (hp x).ne'⟩

theorem power_real (β : ℝ) (m : ℕ) (x y : Layer N L) :
    ((Spectral.power N L β m (x,y)).re : ℂ) = Spectral.power N L β m (x,y) :=
  (power_aux N L β (m-1) x y).1

theorem power_pos (β : ℝ) (m : ℕ) (x y : Layer N L) :
    0 < (Spectral.power N L β m (x,y)).re :=
  (power_aux N L β (m-1) x y).2

theorem hermitian (N L : ℕ+) (β : ℝ) : Large.Cylinder.Hermitian (Vacuum.K N L β) :=
  Vacuum.hermitian N L β

theorem power_symm (β : ℝ) (m : ℕ) (x y : Layer N L) :
    (Spectral.power N L β m (y,x)).re = (Spectral.power N L β m (x,y)).re := by
  have h := Large.Cylinder.Hermitian.comp_power (ρ := Vacuum.law N L)
    (hermitian N L β) (m-1)
  rw [Spectral.power, h x y, Complex.conj_re]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
