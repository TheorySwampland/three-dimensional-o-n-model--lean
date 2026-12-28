module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Area
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! For a fixed history, change the prior on the outer wall along a
straight line. The score has zero mean. Its pairing with every continuous
test equals the difference of the two endpoint predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory Set
open scoped ENNReal

variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z]

/-- Continuous, strictly positive prior densities on a compact angle window.
The finite reference itself may already be restricted to the good inputs. -/
structure Prior (ρ : Measure Z) where
  d : Z → ℝ
  cont : Continuous d
  pos : ∀ z, 0 < d z
  mass : (∫ z, d z ∂ρ) = 1

namespace Prior

variable {ρ : Measure Z} (p q : Prior ρ) {t : ℝ}

def law : Measure Z := ρ.withDensity fun z => ENNReal.ofReal (p.d z)

def out {X : Type} (k : Z → X → ℝ) (x : X) := ∫ z, p.d z * k z x ∂ρ

def mean (m : Z → Fin 2 → ℝ) (i : Fin 2) := ∫ z, p.d z * m z i ∂ρ

def direction (t : ℝ) (z : Z) := (p.d z - q.d z) / blend (p.d z) (q.d z) t

theorem direction_continuous (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (p.direction q t) := by
  exact (p.cont.sub q.cont).div (q.cont.add (continuous_const.mul (p.cont.sub q.cont)))
    fun z => (blend_pos (p.pos z) (q.pos z) ht).ne'

variable [CompactSpace Z] [BorelSpace Z] [IsFiniteMeasure ρ]

theorem integrable : Integrable p.d ρ :=
  p.cont.integrable_of_hasCompactSupport (.of_compactSpace _)

instance : IsProbabilityMeasure p.law where
  measure_univ := by
    rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal p.integrable
        (ae_of_all _ fun z => (p.pos z).le), p.mass, ENNReal.ofReal_one]

omit [CompactSpace Z] [IsFiniteMeasure ρ] in
theorem integral_law (f : Z → ℝ) :
    (∫ z, f z ∂p.law) = ∫ z, p.d z * f z ∂ρ := by
  rw [law, integral_withDensity_eq_integral_toReal_smul p.cont.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun z => by
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (p.pos z).le])

def path (ht : t ∈ Icc (0 : ℝ) 1) : Prior ρ where
  d z := blend (p.d z) (q.d z) t
  cont := q.cont.add (continuous_const.mul (p.cont.sub q.cont))
  pos z := blend_pos (p.pos z) (q.pos z) ht
  mass := by
    have hi : Integrable (fun z => t * (p.d z - q.d z)) ρ :=
      (p.integrable.sub q.integrable).const_mul _
    unfold blend
    rw [integral_add q.integrable hi, integral_const_mul, integral_sub p.integrable q.integrable,
      p.mass, q.mass]
    ring

theorem zero (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ z, p.direction q t z ∂(p.path q ht).law) = 0 := by
  rw [integral_law]
  have h (z : Z) : (p.path q ht).d z * p.direction q t z = p.d z - q.d z :=
    mul_div_cancel₀ _ ((p.path q ht).pos z).ne'
  simp_rw [h]
  rw [integral_sub p.integrable q.integrable, p.mass, q.mass, sub_self]

theorem variance (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ z, p.direction q t z ^ 2 ∂(p.path q ht).law) = fisher ρ p.d q.d t := by
  rw [integral_law]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    have hn := (blend_pos (p.pos z) (q.pos z) ht).ne'
    change blend (p.d z) (q.d z) t * _ = curvature (p.d z) (q.d z) t
    unfold direction curvature
    field_simp

theorem difference (ht : t ∈ Icc (0 : ℝ) 1) {f : Z → ℝ} (hf : Continuous f) :
    (∫ z, p.direction q t z * f z ∂(p.path q ht).law) =
      (∫ z, p.d z * f z ∂ρ) - ∫ z, q.d z * f z ∂ρ := by
  have hi (a : Prior ρ) : Integrable (fun z => a.d z * f z) ρ :=
    (a.cont.mul hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_law, ← integral_sub (hi p) (hi q)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (p.path q ht).d z * (p.direction q t z * f z) = _
  have hh : (p.path q ht).d z * p.direction q t z = p.d z - q.d z :=
    mul_div_cancel₀ _ ((p.path q ht).pos z).ne'
  rw [← mul_assoc, hh, sub_mul]

theorem prediction (ht : t ∈ Icc (0 : ℝ) 1) {f : Z → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂(p.path q ht).law) =
      blend (∫ z, p.d z * f z ∂ρ) (∫ z, q.d z * f z ∂ρ) t := by
  have hi (a : Prior ρ) : Integrable (fun z => a.d z * f z) ρ :=
    (a.cont.mul hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h (z) : (p.path q ht).d z * f z =
      q.d z * f z + t * (p.d z * f z - q.d z * f z) := by
    simp only [path, blend]
    ring
  have hh : Integrable (fun z => t * (p.d z * f z - q.d z * f z)) ρ :=
    ((hi p).sub (hi q)).const_mul _
  rw [integral_law]
  simp_rw [h]
  rw [integral_add (hi q) hh, integral_const_mul, integral_sub (hi p) (hi q)]
  rfl

end Prior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
