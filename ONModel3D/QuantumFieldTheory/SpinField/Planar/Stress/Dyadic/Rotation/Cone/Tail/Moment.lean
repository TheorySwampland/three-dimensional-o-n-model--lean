module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Tail.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Cosh
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Positive Fourier coefficients in one analytic disk

Place mass aₙ at the real point −n. The even Taylor series of the
characteristic function controls the cosh moment of this discrete
measure. It bounds the exponential moment at every smaller height.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Tail

open Complex MeasureTheory Filter Metric Set
open scoped Topology ComplexOrder ENNReal


variable {a : ℕ → ℂ} {F : ℂ → ℂ} {r s : ℝ}

def law (a : ℕ → ℂ) : Measure ℝ :=
  Measure.sum fun n => ENNReal.ofReal ‖a n‖ • Measure.dirac (-(n:ℝ))

theorem finite_law (ha : Summable a) : IsFiniteMeasure (law a) := by
  constructor
  rw [law, Measure.sum_apply _ MeasurableSet.univ]
  simpa using ha.norm.tsum_ofReal_lt_top

private theorem norm_cast {z : ℂ} (hz : 0 ≤ z) : (‖z‖ : ℂ) = z := by
  obtain ⟨hu,hv⟩ := Complex.nonneg_iff.mp hz
  have he : (z.re : ℂ) = z := Complex.ext rfl hv
  calc
    _ = (‖(z.re : ℂ)‖ : ℂ) := by rw [he]
    _ = z := by rw [Complex.norm_real, Real.norm_of_nonneg hu, he]

theorem char_law (hp : ∀ n, 0 ≤ a n) (x : ℝ) :
    charFun (law a) x = wave a x := by
  rw [charFun_apply_real, law, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  refine tsum_congr fun n => ?_
  rw [ENNReal.toReal_ofReal (norm_nonneg _), Complex.real_smul, norm_cast (hp n),
    ofReal_neg, ofReal_natCast, mul_comm (x:ℂ) (-(n:ℂ))]

theorem disk_summable (ha : Summable a) (hp : ∀ n, 0 ≤ a n)
    (hf : DifferentiableOn ℂ F (ball 0 r))
    (he : ∀ᶠ x : ℝ in 𝓝 0, F x = wave a x) (hs : |s| < r) :
    Summable (tilt a s) := by
  let := finite_law ha
  have hb : (fun x : ℝ => F x) =ᶠ[𝓝 0] charFun (law a) :=
    he.mono fun x hx => hx.trans (char_law hp x).symm
  have hi := (Critical.Rotation.cosh_integral hf hb hs).1
  unfold law at hi
  have hh := hi.summable_of_dirac
  refine Summable.of_norm_bounded (g := fun n =>
      2 * (‖a n‖ * Real.cosh ((n : ℝ) * s))) ?_ ?_
  · refine (hh.mul_left 2).congr fun n => ?_
    rw [ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_of_nonneg (Real.cosh_pos _).le,
      mul_neg, Real.cosh_neg, mul_comm s]
  intro n
  rw [norm_tilt, mul_left_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.cosh_eq]
  linarith only [(Real.exp_pos (-(n * s))).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Tail
end
