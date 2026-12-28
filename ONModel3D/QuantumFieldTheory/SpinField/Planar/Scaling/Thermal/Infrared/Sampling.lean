module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-! The lattice observables for the heated covariance. All centering is
done at the actual whole-lattice law of that row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Collision Filter MeasureTheory

/-- A continuous real observation on the original spins. -/
abbrev Observable := C(SpinConfiguration 2, ℝ)

theorem Dipole.continuous_read (H : Dipole) : Continuous H.read :=
  Complex.continuous_re.comp ((continuous_magnetic H.1).mul
    (Complex.continuous_conj.comp (continuous_magnetic H.2)))

variable {S : LatticeFamily}

/-- Smear with the actual scaled vector field of a lattice row. -/
def sample (hS : IsRawField S) (z : UnitFn) (a : Spacing) (H : Dipole) : Observable :=
  ⟨fun σ => H.read ((z a).val • S a σ), H.continuous_read.comp
    ((lattice_scaled hS z).continuous a)⟩

def center (ν : State) (F : Observable) : Observable :=
  F - ContinuousMap.const _ (∫ σ, F σ ∂ν.toMeasure)

/-- The inner dipole is cubically averaged before it is tested at a
distant wall. Its centering law must not be replaced by the box law. -/
def inner (ν : State) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (G : ℝ → ℝ) (H : Dipole) (r : ℝ) : Observable :=
  (48 * G r)⁻¹ • ∑ γ : Cubic, center ν (sample hS z a ((H.rotate γ).scale r))

def outer (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (G : ℝ → ℝ) (A : Dipole) (s : ℝ) : Observable :=
  (G s)⁻¹ • sample hS z a (A.scale s)

theorem integral_center (ν : State) (F : Observable) :
    ∫ σ, center ν F σ ∂ν.toMeasure = 0 := by
  simp only [center, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  rw [integral_sub (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const _)]
  simp

theorem integral_inner (ν : State) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (G : ℝ → ℝ) (H : Dipole) (r : ℝ) :
    ∫ σ, inner ν hS z a G H r σ ∂ν.toMeasure = 0 := by
  simp only [inner, ContinuousMap.smul_apply, ContinuousMap.sum_apply, smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun γ _ =>
    (center ν (sample hS z a ((H.rotate γ).scale r))).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _))]
  simp only [integral_center, Finset.sum_const_zero, mul_zero]

theorem sample_pair (ν : State) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (H A : Dipole) :
    (∫ σ, center ν (sample hS z a H) σ * sample hS z a A σ ∂ν.toMeasure) =
      dipoleCov (law ν S z a) H A := by
  have hv : HasProducts (law ν S z a) := integrable_law ν hS z a
  have hf := (lattice_scaled hS z a).1.aemeasurable (μ := ν.toMeasure)
  erw [dipoleCov_eq hv, law, ProbabilityMeasure.toMeasure_map, integral_map hf
    ((H.continuous_read.sub continuous_const).mul A.continuous_read).aestronglyMeasurable,
    integral_map hf H.continuous_read.aestronglyMeasurable]
  rfl

/-- Exact identification with the covariance on the lattice field law.
There is no limit or asymptotic normalization in this equation. -/
theorem integral_inner_outer (ν : State) (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (G : ℝ → ℝ) (H A : Dipole) (r s : ℝ) :
    (∫ σ, inner ν hS z a G H r σ * outer hS z a G A s σ ∂ν.toMeasure) =
      covariance (law ν S z a) G H A r s := by
  let X (γ : Cubic) := center ν (sample hS z a ((H.rotate γ).scale r))
  let Y := sample hS z a (A.scale s)
  have hi (γ : Cubic) : Integrable (fun σ => X γ σ * Y σ) ν.toMeasure :=
    ((X γ).continuous.mul Y.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [inner, outer, ContinuousMap.smul_apply, ContinuousMap.sum_apply, smul_eq_mul]
  simp_rw [mul_mul_mul_comm (48 * G r)⁻¹ _ (G s)⁻¹, Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum _ (fun γ _ => hi γ)]
  simp only [X, Y, sample_pair, covariance, div_eq_mul_inv, mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
