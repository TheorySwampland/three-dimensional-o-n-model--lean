module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Square

/-! The first bound of the mirror norm by the sixth moment, in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}
    {P : Parity}

open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {C M : ℝ}

theorem mirror_second (hν : Row β ν)
    (hX : IsBoundedObservable X) (s : ℕ) :
    mirror ν X s ≤ Real.sqrt (∫ σ, |X σ|^2 ∂ν.toMeasure) := by
  let θ := fun σ : SpinConfiguration 2 => σ ∘ QFTInfra.LatticeMaximalCorrelation.axisReflection 2
      (2*s)
  have hθ : MeasurePreserving θ ν.toMeasure ν.toMeasure :=
    by simpa only [Normal.axis_mirror] using
      (Normal.axis 2).mirror_preserving hν.reflected (2*s)
  have hb : IsBoundedObservable (X ∘ θ) :=
    ⟨hX.1.comp hθ.measurable, let ⟨C,hC⟩ := hX.2; ⟨C, fun σ => hC _⟩⟩
  have he := Transfer.invariant hθ (bounded_pow hX 2).1
  have hh := (hX.mul hb).integrable ν
  have h₁ := (bounded_pow hX 2).integrable ν
  have h₂ := (bounded_pow hb 2).integrable ν
  have h := integral_mono (hh.add hh) (h₁.add h₂) (by
    intro σ
    simp only [Pi.add_apply, sq_abs]
    nlinarith [sq_nonneg (X σ - (X ∘ θ) σ)])
  rw [integral_add' hh hh, integral_add' h₁ h₂] at h
  have he' : (∫ σ, |(X ∘ θ) σ|^2 ∂ν.toMeasure) = ∫ σ, |X σ|^2 ∂ν.toMeasure := he
  rw [he'] at h
  rw [mirror]
  apply Real.sqrt_le_sqrt
  change (∫ σ, X σ * (X ∘ θ) σ ∂ν.toMeasure) ≤ _
  linarith only [h]

private theorem moment_second (hX : Test r X P) (hM : 0 < M) (h : moment β r X ≤ M^6) :
    (∫ σ, |X σ|^2 ∂(freeCube β (2*r)).toMeasure) ≤ 2 * M^2 := by
  let μ := freeCube β (2*r)
  have hs := (bounded_pow hX.bounded 2).integrable μ
  have ht := (bounded_pow hX.bounded 6).integrable μ
  have hp (σ) : M^4 * |X σ|^2 ≤ M^6 + |X σ|^6 := by
    rcases le_total |X σ| M with hh | hh
    · have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hh 2)
        (pow_nonneg hM.le 4)
      nlinarith only [h₁, show 0 ≤ |X σ|^6 by positivity]
    · have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM.le hh 4) (sq_nonneg |X σ|)
      nlinarith only [h₂, pow_nonneg hM.le 6]
  have hle := integral_mono (hs.const_mul (M^4)) ((integrable_const (M^6)).add ht) hp
  erw [integral_const_mul, integral_add (integrable_const (M^6)) ht,
    integral_const, probReal_univ, one_smul] at hle
  apply le_of_mul_le_mul_left _ (pow_pos hM 4)
  exact hle.trans ((add_le_add le_rfl h).trans_eq (by ring))

theorem initial (hν : Row β ν) (hC : 0 < C)
    (hc : Price β r C) (hr : 0 < r) (hX : Test r X P) (hM : 0 < M)
    (hm : moment β r X ≤ M^6) (s : ℕ) : mirror ν X s ≤ Real.sqrt (2*C) * M := by
  have h := state_le hν hC hc hr (bounded_pow hX.bounded 2)
    (fun _ _ h => congrArg (fun z => |z|^2) (hX.support h))
  simp only [abs_pow,abs_abs] at h
  refine (mirror_second hν hX.bounded s).trans
    ((Real.sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_left
        (moment_second hX hM hm) hC.le))).trans_eq ?_)
  rw [show C * (2*M^2) = 2*C*M^2 by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hM.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Odd
end
