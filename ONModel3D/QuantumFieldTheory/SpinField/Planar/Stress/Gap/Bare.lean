module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Magnetic

/-!
# Change of unit in the one-insertion test

The bare tests have split coefficient one, even before the magnetic
shear is known to be nonzero. Their span is independent of the final
choice of a nonzero normalization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {m : ℕ}

variable {c : Part} {n : ℕ → ℕ} {Z : Local c n} {a p : ℝ}
    {G H : ScalarStressKernel 2 (Fin 2)}

theorem Local.Presents.change (hp : Z.Presents ν z G a) {b : ℝ}
    (he : ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m), Function.Injective (withCenter y) →
      a * target G c l y = b * target H c l y) :
    Z.Presents ν z H b := by
  intro J d hd
  filter_upwards [hp J d hd] with j hj m hm l x hx
  rw [← he l _ (band_distinct hx)]
  exact hj m hm l x hx

theorem Visible.change (hv : Visible ν z G c p) {q : ℝ}
    (he : ∀ {m : ℕ} (l : Fin m → Fin 2) (y : Config 2 m), Function.Injective (withCenter y) →
      target G c l y = q * target H c l y) : Visible ν z H c p := by
  intro n hn Z hd
  obtain ⟨φ, hφ, a, hp⟩ := hv n hn Z hd
  refine ⟨φ, hφ, a * q, hp.change ?_⟩
  intro m l y hy
  rw [he l y hy, mul_assoc]

/-- The actual test before choosing a unit. -/
def bareProbe (K : Kernel 2) (Δ : ℝ) := magneticProbe K Δ (Shear.bareUnit Δ)

theorem bare_target (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hB : B ≠ 0)
    (c : Part) (l : Fin m → Fin 2) {y : Config 2 m} (hy : Function.Injective (withCenter y)) :
    target (bareProbe K Δ) c l y =
      (B / Shear.bareUnit Δ) * target (magneticProbe K Δ B) c l y := by
  rw [bareProbe, magneticProbe_target, magneticProbe_target]
  have hlim (b : ℝ) := Shear.single_of_scaling hν hS h (polarization c) b l (p := (0, y)) hy
  refine tendsto_nhds_unique (hlim _) (((hlim B).const_mul _).congr ?_)
  intro r
  have hd : 0 < Δ := one_half_pos.trans h.lower
  have he : B / Shear.bareUnit Δ * (-(3 * Δ) / (8 * Real.pi * B)) = 1 := by
    unfold Shear.bareUnit
    field_simp
  simp only [splitStress, Shear.bare_coefficient hd, ← mul_assoc, he]

theorem Visible.calibrated (hv : Visible ν z (bareProbe K Δ) c p)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hB : B ≠ 0) :
    Visible ν z (magneticProbe K Δ B) c p :=
  hv.change (q := B / Shear.bareUnit Δ) fun l _ hy => bare_target hν hS h hB c l hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
