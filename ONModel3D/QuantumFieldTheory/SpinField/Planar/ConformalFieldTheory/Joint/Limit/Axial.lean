module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Center

/-!
# The bond current against one determinant of two spins

A determinant of vanishing physical size, in the unit of its two-point
function, differs from the contracted bond current by a negligible
error. The direction of the lattice pair may converge to any vector. The
coefficient of the continuum splitting agrees with this unit when the
spacing is small at a fixed width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Current.Lattice (SpinPairMeasurement axialCoefficient currentCoefficient)
open Current.Lattice.PointSplitting (displacement direction directed reach cross factor Replaces
  Probe)
open Joint.Compact (Tame Negligible)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {P : Current.Mixed} {Δ C B : ℝ}
    {a : ℕ → Spacing} {ξ : ℕ → Site} {u v : Point 2} {h₀ : ℝ}

/-- The oriented area of the spin at the origin and the spin at ξ. -/
def area (ξ : Site) : Observable := fun σ => cross (σ 0) (σ ξ)

theorem area_bounded (ξ : Site) : IsBoundedObservable (area ξ) :=
  ((coordinate_bounded 0 0).mul (coordinate_bounded ξ 1)).sub
    ((coordinate_bounded 0 1).mul (coordinate_bounded ξ 0))

theorem pair_area (ν : ProbabilityMeasure (SpinConfiguration 2)) (ξ : Site) :
    Current.Lattice.PointSplitting.pair ν ξ 0 = factor ν ξ • area ξ :=
  funext fun σ => Current.Lattice.PointSplitting.pair_cross ν ξ σ

theorem directed_tame (hb : BoundedPrediction) (ha : Vanishing a) (v : Point 2) :
    Tame a fun k => ((a k).val⁻¹ ^ 2) • directed v where
  bounded k := (Current.Lattice.PointSplitting.directed_bounded v).smul _
  support := by
    refine ⟨fun _ => 1, ?_, fun k σ τ h => ?_⟩
    · simpa only [Nat.cast_one, mul_one] using
        (show Tendsto (fun k => (a k).val) atTop (𝓝 0) from ha)
    · simp only [Pi.smul_apply, Current.Lattice.PointSplitting.directed_local v h]
  prediction ρ p hρ hp :=
    Current.Lattice.PointSplitting.directed_eventually_bounded hb hρ hp v

/-- One determinant in its own unit replaces the current. The factor t
allows any other unit with the same limit. -/
theorem area_negligible (hr : Replaces ν) (hb : BoundedPrediction) (ha : Vanishing a)
    (hξ : Tendsto (fun k => radius (displacement (ξ k))) atTop atTop)
    (hs : Tendsto (fun k => (a k).val * radius (displacement (ξ k))) atTop (𝓝 0))
    (hd : Tendsto (fun k => direction (ξ k)) atTop (𝓝 v)) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 1)) :
    Negligible a fun k => t k • (((a k).val⁻¹ ^ 2) •
      Current.Lattice.PointSplitting.pair ν (ξ k) 0) - ((a k).val⁻¹ ^ 2) • directed v := by
  refine negligible_rescale (directed_tame hb ha v) ?_ ht
  have hq : Tendsto (fun k => (a k).val * (reach (ξ k) : ℝ)) atTop (𝓝 0) := by
    have h := hs.add ha
    rw [add_zero] at h
    refine squeeze_zero (fun k => mul_nonneg (a k).property.le (Nat.cast_nonneg _))
      (fun k => ?_) h
    calc
      _ ≤ (a k).val * (radius (displacement (ξ k)) + 1) := mul_le_mul_of_nonneg_left
        (Current.Lattice.PointSplitting.reach_lt (ξ k)).le (a k).property.le
      _ = _ := by rw [mul_add, mul_one]
  obtain ⟨r, hr', hs'⟩ := (directed_tame hb ha v).support
  refine Negligible.of_vanish (fun k =>
    ((Current.Lattice.PointSplitting.pair_bounded ν (ξ k)).smul _).sub
      ((Current.Lattice.PointSplitting.directed_bounded v).smul _)) ?_ fun ρ p hρ hp => ?_
  · obtain ⟨q, hq', hd'⟩ := support_add hq hr'
      (fun k => Current.Lattice.PointSplitting.pair_local ν (ξ k)) hs'
    refine ⟨q, hq', fun k σ τ he => ?_⟩
    simp only [Pi.sub_apply, Pi.smul_apply, (hd' k).1 he] at *
    have h := (hd' k).2 he
    simp only [Pi.smul_apply] at h
    rw [h]
  · exact Current.Lattice.PointSplitting.slot_error (z := id) (c := Probe.pair ξ) hr hb hρ hp
      ⟨hξ, hs⟩ hd

/-- The coefficient of the splitting at half-width h. -/
def axialScale (Δ B h : ℝ) : ℝ := (2 * h) ^ (2 * Δ - 2) / (8 * Real.pi * B)

/-- The coefficient of the splitting in the unit of the lattice pair. -/
def axialRatio (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B h : ℝ) (b : Spacing) (ξ : Site) : ℝ :=
  axialScale Δ B h * (z b).val ^ 2 * b.val ^ 2 / factor ν ξ

theorem axialRatio_smul (z : Spacing → Spacing) (Δ B h : ℝ) (b : Spacing) {ξ : Site}
    (hf : factor ν ξ ≠ 0) : axialRatio ν z Δ B h b ξ • ((b.val⁻¹ ^ 2) •
      Current.Lattice.PointSplitting.pair ν ξ 0) =
        (axialScale Δ B h * (z b).val ^ 2) • area ξ := by
  have hb : b.val ≠ 0 := b.property.ne'
  rw [pair_area, smul_smul, smul_smul]
  congr 1
  unfold axialRatio
  field_simp

/-- At a fixed width the two units agree in the limit of small spacing. -/
theorem axialRatio_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hB : SpinPairMeasurement ν K Δ C B P)
    (ha : Vanishing a) (hh : 0 < h₀) (hu : radius u = 2 * h₀)
    (hξ : Tendsto (fun k => position (a k) (ξ k)) atTop (𝓝 u)) :
    Tendsto (fun k => axialRatio ν z Δ B h₀ (a k) (ξ k)) atTop (𝓝 1) := by
  have hw : 0 < 2 * h₀ := by positivity
  have hu' : u ≠ 0 := by
    rintro rfl
    simp [radius] at hu
    exact hh.ne hu.symm
  have hq := Current.Lattice.PointSplitting.reach_atTop (length_atTop ha hu' hξ)
  have hB₀ := hB.positive
  have hC : 0 < C := by
    rw [hB.coefficient, currentCoefficient]
    positivity
  have hl := (((((length_tendsto hξ).pow 2).mul (twoPoint_tendsto hν hS h ha hu' hξ)).const_mul
    (axialScale Δ B h₀)).div (((hB.axial 0).comp hq).const_mul (4 * Real.pi)) (by positivity))
  have he : axialScale Δ B h₀ * (radius u ^ 2 * (2 * radius u ^ (-2 * Δ))) / (4 * Real.pi * C) =
      1 := by
    have hp : (2 * h₀) ^ (2 * Δ - 2) * ((2 * h₀) ^ 2 * (2 * h₀) ^ (-2 * Δ)) = 1 := by
      rw [← Real.rpow_natCast (2 * h₀) 2, ← Real.rpow_add hw, ← Real.rpow_add hw,
        show 2 * Δ - 2 + (((2 : ℕ) : ℝ) + -2 * Δ) = 0 by push_cast; ring, Real.rpow_zero]
    rw [hu, hB.coefficient, currentCoefficient, axialScale]
    calc
      _ = (2 * h₀) ^ (2 * Δ - 2) * ((2 * h₀) ^ 2 * (2 * h₀) ^ (-2 * Δ)) := by
        field_simp
        ring
      _ = 1 := hp
  rw [he] at hl
  refine hl.congr fun k => ?_
  simp only [Pi.div_apply, axialRatio, factor, Function.comp_apply, div_div_eq_mul_div]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit
end
