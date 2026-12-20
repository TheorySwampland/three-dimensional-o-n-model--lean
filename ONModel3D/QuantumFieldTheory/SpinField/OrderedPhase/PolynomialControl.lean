module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.InfraredControl
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Vector
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Image
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Encoding

/-! Transport of the centered Green-form bound to polynomial coordinates.
The common parameter can be chosen before the ergodic state. See the
joint long-wave limit in embedding/polynomial.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Infrared PolynomialField

variable {N M : ℕ+} {β D : ℝ} {Q : Spin N → Spin M}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem centered_imageConfig (hQ : Continuous Q) (ν : ProbabilityMeasure (SpinConfiguration N))
    (f : Source M) (σ : SpinConfiguration N) :
    centered (imageLaw Q ν) f (imageConfig Q σ) =
      center ν (fun s => (Q s).val) f σ := by
  unfold centered
  rw [integral_imageLaw Q ν hQ (continuous_couple f)]
  rfl

theorem infraredControl_imageLaw (hQ : Continuous Q) (ht : IsTranslationInvariant ν)
    (hb : CenteredBound D ν (fun s => (Q s).val)) :
    InfraredControl (D+1)⁻¹ (imageLaw Q ν) := by
  refine ⟨stationary_imageLaw hQ ht,fun f t => ?_⟩
  rw [integral_imageLaw Q ν hQ (F := fun σ => Real.exp (t * centered (imageLaw Q ν) f σ))
    (continuous_const.mul (continuous_centered _ _)).rexp]
  simp_rw [centered_imageConfig hQ]
  refine (hb f t).trans (Real.exp_le_exp.mpr ?_)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (by norm_num)
  rw [div_inv_eq_mul,mul_comm (greenForm f)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (greenForm_nonneg f)

theorem exists_infraredControl_imageLaw (hβ : 0 < β)
    (hQ : ∀ j : Fin M, IsPolynomial (fun s => (Q s).val j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν : ProbabilityMeasure (SpinConfiguration N),
      IsErgodicGibbsState β ν → InfraredControl δ (imageLaw Q ν) := by
  obtain ⟨D,hD,hb⟩ := exists_centered_bound (Q := fun s => (Q s).val) hβ hQ
  have hc : Continuous Q := continuous_induced_rng.mpr
    (continuous_of_coordinates (Q := fun s => (Q s).val) hQ)
  exact ⟨(D+1)⁻¹,by positivity,fun ν he =>
    infraredControl_imageLaw hc he.2.1 (hb ν he)⟩

theorem exists_infraredControl_encode (N : ℕ+) (hβ : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν : ProbabilityMeasure (SpinConfiguration N),
      IsErgodicGibbsState β ν → InfraredControl δ (imageLaw (encode N) ν) :=
  exists_infraredControl_imageLaw hβ (polynomial_encode N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
