module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Moment

/-! Grouping all scalar reports by site produces one complex
field, including repeated reports and both colors. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge.Prediction
open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open scoped Topology ComplexConjugate ENNReal
variable {I K L : Type} [Fintype K] [Fintype L]
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
variable [Fintype I]

def linear (d z : I → ℂ) := ∑ i, (conj (d i) * z i + d i * conj (z i))

theorem action_add (J : I → I → ℝ) (h d z : I → ℂ) :
    Clone.action J (h + d) z = Clone.action J h z + linear d z := by
  simp only [Clone.action, linear, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  ring

variable [DecidableEq I]

theorem linear_off (S : Finset I) (d z w : I → ℂ) :
    linear d (off S z + w) = linear (off S d) z + linear d w := by
  rw [linear,linear,linear,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [off, hi]
  ring

namespace Channel
variable (A : Channel I K)

def external (y : K → ℝ) (i : I) : ℂ :=
  ∑ k, if A.atSite k = i then ((y k * A.amp k / 2 : ℝ) : ℂ) * unit (A.color k) else 0

omit [Fintype I] [DecidableEq I] in
private theorem slot (r t : ℝ) (a z : ℂ) :
    conj (((t/2:ℝ) : ℂ) * a) * ((r : ℂ) * z) +
    ((t/2:ℝ) : ℂ) * a * conj ((r : ℂ) * z) = ↑(r * t * (a * conj z).re) := by
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.mul_im] <;> ring

theorem external_spin (y : K → ℝ) (q : I → ℝ) (σ : I → Spin 2) :
    linear (A.external y) (spin q σ) = ↑(∑ k, y k * A.radial q σ k) := by
  simp only [linear, external, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (A.atSite k)]
  · rw [ite_eq_left rfl]
    have he : spin q σ (A.atSite k) =
        ↑(Real.sqrt (q (A.atSite k))) * (XY.point (σ (A.atSite k)) : ℂ) := rfl
    rw [he,slot,unit,axis,radial,signal]
    push_cast
    ring
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem external_splice (S : Finset I) (y : K → ℝ) (q : I → ℝ) (η ξ : I → Spin 2) :
    ↑(∑ k, y k * A.radial (freeze S q) (splice S η ξ) k) =
      linear (off S (A.external y)) (spin q η) +
        (↑(∑ k, y k * A.radial (freeze S 0) ξ k) : ℂ) := by
  rw [← A.external_spin, ← A.external_spin]
  have he : spin (freeze S 0) ξ = fixed S ξ := by
    funext i
    by_cases hi : i ∈ S <;> simp [spin,Clone.amplitude,freeze,fixed,hi]
    rfl
  rw [freeze_spin, linear_off, he]

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
