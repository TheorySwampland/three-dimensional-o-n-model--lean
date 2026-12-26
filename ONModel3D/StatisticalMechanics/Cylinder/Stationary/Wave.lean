module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Definition

/-! The positive vacuum wave has unit squared mass and is invariant under every symmetry of the layer kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

theorem vacuum_pos (β : ℝ) (x : Layer N L) :
    0 < (vacuum N L β x).re ∧ (vacuum N L β x).im = 0 :=
  (Vacuum.positive_invariant (Vacuum.vacuum N L β)).choose_spec.1 x

theorem vacuum_eigen (N L : ℕ+) (β : ℝ) :
    IsEigenfunction β (Vacuum.lead N L β) (vacuum N L β) :=
  (Vacuum.positive_invariant (Vacuum.vacuum N L β)).choose_spec.2.2

theorem lift_pos (N L : ℕ+) (β : ℝ) : 0 < ‖Vacuum.lift (vacuum N L β)‖ :=
  norm_pos_iff.mpr fun h => Vacuum.wave_ne_zero (vacuum_pos β)
    (Vacuum.lift_injective N L (h.trans (map_zero _).symm))

theorem wave_pos (β : ℝ) (s : Layer N L) : 0 < wave N L β s := by
  refine div_pos (norm_pos_iff.mpr ?_) (lift_pos N L β)
  exact fun h => (vacuum_pos β s).1.ne' (congrArg Complex.re h)

theorem wave_cast (β : ℝ) (s : Layer N L) :
    (wave N L β s : ℂ) = vacuum N L β s / (‖Vacuum.lift (vacuum N L β)‖ : ℂ) := by
  have he : vacuum N L β s = ((vacuum N L β s).re : ℂ) :=
    Complex.ext rfl (vacuum_pos β s).2
  simp only [wave, ContinuousMap.coe_mk, Complex.ofReal_div]
  rw [he, Complex.norm_real, Real.norm_of_nonneg (vacuum_pos β s).1.le]

theorem wave_mass (N L : ℕ+) (β : ℝ) :
    (∫ s, wave N L β s ^ 2 ∂Vacuum.law N L) = 1 := by
  simp only [wave, ContinuousMap.coe_mk, div_pow, integral_div, ← Vacuum.norm_lift_sq]
  exact div_self (pow_ne_zero _ (lift_pos N L β).ne')

theorem wave_fixed (β : ℝ) (u : Layer N L ≃ₜ Layer N L)
    (hu : MeasurePreserving u (Vacuum.law N L) (Vacuum.law N L))
    (hk : ∀ s t, kernel β (u s) (u t) = kernel β s t) (s : Layer N L) :
    wave N L β (u s) = wave N L β s := by
  have he : vacuum N L β (u s) = vacuum N L β s :=
    DFunLike.congr_fun (Vacuum.fixed u hu hk (Vacuum.vacuum N L β) (vacuum_eigen N L β)) s
  simp only [wave, ContinuousMap.coe_mk, he]

theorem wave_turn (β : ℝ) (g : GroupO N) (s : Layer N L) :
    wave N L β (Vacuum.turn L g s) = wave N L β s :=
  wave_fixed β _ (Vacuum.turn_preserving L g) (Vacuum.kernel_turn β g) _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
