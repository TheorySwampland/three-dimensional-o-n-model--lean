module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Result

/-! The free state's invariance under reflection makes the diagonal
complex pairing real. Its real part is the reflected seminorm on the
closed positive half of the lattice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open MeasureTheory NonGaussian Scaling.Collision
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate

theorem form {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    {F : SpinConfiguration 2 → ℂ} (hf : Local F) :
    let s := ∫ σ, conj (F (flip σ)) * F σ ∂ν.toMeasure
    s.im = 0 ∧ 0 ≤ s.re := by
  obtain ⟨hc,B,hB,hs,hlocal⟩ := hf
  let g := fun σ => conj (F (flip σ)) * F σ
  constructor
  · apply Complex.conj_eq_iff_im.mp
    have hp : MeasurePreserving flip ν.toMeasure ν.toMeasure :=
      Replica.Reflect.flip_preserving hν 0 0
    have hi : Function.Involutive flip := Replica.Reflect.flip_involutive 0 0
    let e : SpinConfiguration 2 ≃ᵐ SpinConfiguration 2 :=
      ⟨hi.toPerm flip, hp.measurable, hp.measurable⟩
    change conj (∫ σ, g σ ∂ν.toMeasure) = _
    rw [← integral_conj]
    refine Eq.trans ?_ (hp.integral_comp e.measurableEmbedding g)
    apply integral_congr_ae
    filter_upwards with σ
    simp only [g, map_mul, starRingEnd_self_apply, hi σ, mul_comm]
  · have hm := Dipole.mirrorPair_nonneg_right hν 0 hB hs hc hlocal
    rw [Dipole.mirrorPair, Normal.axis_mirror, Dipole.realPair] at hm
    have hg : Continuous g :=
      (Complex.continuous_conj.comp (hc.comp (Replica.Reflect.continuous_flip 0 0))).mul hc
    refine hm.trans_eq (Eq.trans ?_ (integral_re
      (hg.integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _))))
    apply integral_congr_ae
    filter_upwards with σ
    exact congrArg Complex.re (mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
