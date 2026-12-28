module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Control

/-! Second moments of dimensionless mixed derivatives and the fourth
moment of an external product test, in the same finite design. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Posterior Posterior.Cluster


variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I}
    {h a B : ℝ} {n : ℕ}

def unitMixed (ν : Grid.Law) (T : Grid.Table I) (h : ℝ)
    (i : Fin n → I) (d : Fin n → Axis) (p : Sample I) : ℝ :=
  mixed ν T.signal (normal T h).velocity (output T.signal p) n i d

theorem normal_eq (ν : Grid.Law) (T : Grid.Table I) (h : ℝ)
    (i : Fin n → I) (d : Fin n → Axis) (p : Sample I) :
    unitMixed ν T h i d p =
      h ^ Chain.steps d * mixed ν T.signal T.velocity (output T.signal p) n i d := by
  rw [← Chain.cost_prod]
  exact relabel_mixed (τ := MeasurableEquiv.refl _) (f := Equiv.refl _)
    (R := T.signal) (S := T.signal) (y := output T.signal p) (z := output T.signal p)
    (V := T.velocity) (W := (normal T h).velocity) (a := Chain.cost h)
    (MeasurePreserving.id _) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => rfl) n i d

def mixedPrice (a B : ℝ) (I : Type) [Fintype I] : ℝ :=
  mixedCost a B ^ 2 * (scaleCost a B * Grid.dimension I ^ 8)

theorem Bounds.mixed_square (ht : Bounds ν h a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (i : Fin n → I) (d : Fin n → Axis) :
    Square (Chain.Detector.joint ν I).toMeasure (unitMixed ν T h i d) (mixedPrice a B I) := by
  have hs := fun j => (ht.signal j).measurable
  have hv := fun j d c => (ht.velocity j d c).measurable
  have hm : Measurable (unitMixed ν T h i d) :=
    (measurable_mixed ν hs hv n i d).comp (measurable_output hs)
  refine square_le (scale_square ha hB ht.signal) hm (D := mixedCost a B) ?_
  intro p
  rw [abs_of_nonneg (pow_nonneg (size_pos (output T.signal p)).le 3)]
  exact mixed_bound ha hB ht.signal ht.velocity _ _ _ _

def productPrice (a B c : ℝ) (I : Type) [Fintype I] : ℝ :=
  ((1 + |c|) ^ 2)^2 * (scaleCost a B * Grid.dimension I ^ 8)

theorem product_size (c : ℝ) (Y : I → ℝ) (i j : I) :
    |(Y i * Y j - c) ^ 2| ≤ (1 + |c|) ^ 2 * |size Y ^ 3| := by
  have hp := one_le_size Y
  have hx : |Y i * Y j| ≤ size Y := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|Y i| - |Y j|), sq_abs (Y i), sq_abs (Y j),
      sq_le_size Y i, sq_le_size Y j]
  have hu : |Y i * Y j - c| ≤ (1 + |c|) * size Y := by
    refine (abs_sub _ _).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add hx (le_mul_of_one_le_right (abs_nonneg _) hp)
  have hs := size_pos Y
  rw [abs_pow, abs_of_pos (pow_pos hs 3)]
  refine (pow_le_pow_left₀ (abs_nonneg _) hu 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by norm_num : 2 ≤ 3)) (sq_nonneg _)

theorem Bounds.product_square {U : Grid.Table (I ⊕ Fin 2)}
    (ht : Bounds ν h a B U) (ha : 0 < a) (hB : 1 ≤ B) (c : ℝ) :
    Square (Chain.Detector.joint ν (I ⊕ Fin 2)).toMeasure (fun p => (product U p - c)^2)
      (productPrice a B c (I ⊕ Fin 2)) := by
  have hy := measurable_output (fun j => (ht.signal j).measurable)
  have hm : Measurable (fun p => (product U p - c)^2) :=
    ((((measurable_pi_apply (leftLabel I)).comp hy).mul ((measurable_pi_apply (rightLabel I)).comp hy)).sub measurable_const).pow_const 2
  exact square_le (scale_square ha hB ht.signal) hm
    (fun p => product_size c (output U.signal p) (leftLabel I) (rightLabel I))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
