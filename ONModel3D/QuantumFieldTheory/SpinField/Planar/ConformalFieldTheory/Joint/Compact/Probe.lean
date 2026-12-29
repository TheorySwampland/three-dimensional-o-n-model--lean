module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result

/-!
# Magnetic pairs and bonds as tame insertions

A determinant of two spins at a distance which diverges in lattice units
and vanishes in physical units is tame in its own unit. If its direction
converges, it differs from the contracted bond current by a negligible
insertion. No information beyond the measured current is needed.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress.Fixed Stress.Fixed.Construction
open Current.Lattice (IsLatticeCurrent SpinPairMeasurement)
open Current.Lattice.PointSplitting
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ C B : ℝ} {P : Current.Mixed}
    {L : Current.Insertion} {a : ℕ → Spacing} {v : Point 2}

/-- The comparison of long pairs with bonds follows from the given
lattice current in the measured unit. -/
theorem replaces_current (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hJ : IsLatticeCurrent ν S z μ K Δ C P L)
    (hB : SpinPairMeasurement ν K Δ C B P) : Replaces ν := by
  have hs := (Equator.Window.Ramp.Shell.nine_free hν).singleBox hS h
  exact replaces_of_current hν hS h Current.bounded_twist hs
    (Current.Lattice.Sector.quadratic_transfer hν hS h Current.bounded_twist hs) hJ hB

theorem boundedPrediction_free (hν : IsFreeBoundaryState betaChi ν) :
    Stress.Fixed.Gap.Screen.Flow.BoundedPrediction :=
  Current.Lattice.Bound.boundedPrediction hν Current.bounded_twist

/-- Spins, bonds and pairs of intermediate length are tame. -/
theorem tame_probe (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hr : Replaces ν) (ha : Vanishing a)
    {l : Current.Lattice.PointSplitting.Slot} (hl : ∀ c, l = .inr c → c.Fits a) :
    Tame a (fun k => origin ν z (a k) k l) where
  bounded k := origin_bounded ν z (a k) k l
  support := ⟨fun k => wide k l, wide_zero ha hl, fun k => origin_local ν z (a k) k l⟩
  prediction ρ p hρ hp := by
    match l with
    | .inl i =>
      obtain ⟨E, _, hE⟩ := spin_of_twist hν hS h Current.bounded_twist a p ρ ha hρ hp
      exact ⟨E, hE.mono fun _ hk => hk i⟩
    | .inr c =>
      obtain ⟨E, _, hE⟩ := probe_bounded hr (boundedPrediction_free hν) z hρ hp (hl c rfl)
      exact ⟨E, hE⟩

/-- A probe with converging direction against the contracted bonds. -/
theorem negligible_probe (hν : IsFreeBoundaryState betaChi ν) (hr : Replaces ν)
    (ha : Vanishing a) {c : Probe} (hc : c.Fits a)
    (hv : Tendsto (fun k => c.polarization k) atTop (𝓝 v)) :
    Negligible a (fun k => origin ν z (a k) k (.inr c) - ((a k).val⁻¹ ^ 2) • directed v) := by
  refine Negligible.of_vanish (fun k => (origin_bounded ν z (a k) k (.inr c)).sub
    ((directed_bounded v).smul _)) ⟨fun k => wide k (.inr c) + 1, ?_, fun k σ τ he => ?_⟩
    fun ρ p hρ hp => slot_error hr (boundedPrediction_free hν) hρ hp hc hv
  · have h₀ : Tendsto (fun k => (a k).val) atTop (𝓝 0) := ha
    have h := (wide_zero ha (l := .inr c) fun _ hd => by
      rwa [← Sum.inr.inj hd]).add h₀
    rw [add_zero] at h
    refine h.congr fun k => ?_
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  · have h₁ := dependsOn_box_mono (Nat.le_add_right _ 1) (origin_local ν z (a k) k (.inr c)) he
    have h₂ := dependsOn_box_mono (Nat.le_add_left 1 (wide k (.inr c))) (directed_local v) he
    simp only [Pi.sub_apply, Pi.smul_apply, h₁, h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Compact
end
