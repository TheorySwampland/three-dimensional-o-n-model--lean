module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Marginal
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Sphere
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Magnetization

/-! The height of a uniform spin has an inverse square-root moment.
The set where this height is zero stays null under the periodic Gibbs law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius

open MeasureTheory Filter PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Replacement (sphere_height_ne)
open Stiffness.Stem (exists_axes exists_price)
open scoped InnerProductSpace ENNReal

variable {N : ℕ+}

def price (s : Spin N) : ℝ := |s.val 0| ^ (-(1:ℝ)/2)

theorem price_nonneg (s : Spin N) : 0 ≤ price s := Real.rpow_nonneg (abs_nonneg _) _

theorem measurable_price : Measurable (price (N := N)) :=
  (((EuclideanSpace.proj (0:Fin N)).continuous.comp continuous_subtypeVal).abs.measurable).pow_const _

private def pole (N : ℕ+) : Spin N := ⟨EuclideanSpace.single 0 1, by simp⟩

private theorem height (s : Spin N) : ⟪(pole N).val,s.val⟫_ℝ = s.val 0 := by
  simp [pole,EuclideanSpace.inner_single_left]

theorem sphere_nonzero (N : ℕ+) : ∀ᵐ s ∂sphereLaw N, s.val 0 ≠ 0 := by
  filter_upwards [sphere_height_ne (pole N)] with s hs
  rw [← height s]
  exact hs

theorem price_bound (hN : 2 ≤ N.val) :
    ∃ K : ℝ, 1 ≤ K ∧ ∫⁻ s, ENNReal.ofReal (price s) ∂sphereLaw N ≤ ENNReal.ofReal K := by
  obtain ⟨E,hp⟩ := exists_axes hN (norm_eq_of_mem_sphere (pole N))
  obtain ⟨K,hK,h⟩ := exists_price N (θ := 1/2) (by norm_num) (by norm_num)
  refine ⟨K,hK,le_trans (lintegral_mono_ae ?_) (h E)⟩
  filter_upwards [sphere_nonzero N] with s hs
  have hq : |⟪E.q,s.val⟫_ℝ| ≤ 1 :=
    (abs_real_inner_le_norm ..).trans_eq (by rw [E.norm_q,norm_eq_of_mem_sphere,one_mul])
  apply ENNReal.ofReal_le_ofReal
  rw [hp,height,price,Real.rpow_def_of_pos (abs_pos.mpr hs),Real.exp_le_exp]
  linarith only [Real.log_nonpos (abs_nonneg _) hq]

variable {I : Type} [AddCommGroup I] [Fintype I]

theorem nonzero (N : ℕ+) (β : ℝ) (p : Site →+ I) (h : ℝ) :
    ∀ᵐ σ ∂Ghost.law N β p h, ∀ i, Sign.axis σ i ≠ 0 := by
  have hac : Ghost.law N β p h ≪ spinProduct N I :=
    (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)
  apply hac.ae_le
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : I => sphereLaw N) i).quasiMeasurePreserving.ae
      (sphere_nonzero N)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius
end
