module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Stable

/-! # Successive corrections in the reflected column seminorm -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open ProbabilityTheory
open StatisticalMechanics hiding shift
open Stress.Fixed (gibbsAverage)
open Stress.Fixed.Shell.Slide (bounded_flip)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
variable {Λ : Finset Site}

variable {U V : Column} {a b : ℝ}

/-- A scale-local correction with a bound on each of its three
column entries after time displacement. -/
def Adjustment (ν : Collision.State) (d : ℕ) (F : Observable) (a : ℝ) : Prop :=
  ∃ U : Column, Ready U ∧ divergence U = F ∧ ∀ i, size ν (gap d) (U i) ≤ a

theorem Adjustment.zero (ν : Collision.State) (d : ℕ) : Adjustment ν d 0 0 := by
  refine ⟨0,fun _ => Localized.zero,?_,fun _ => (size_zero ..).le⟩
  simpa only [zero_smul] using divergence_smul 0 (0 : Column)

theorem Adjustment.lift (h : Adjustment ν d X a) : Lift ν d X (3*a^2) := by
  obtain ⟨U,hu,rfl,ha⟩ := h
  refine ⟨U,hu,rfl,?_⟩
  simpa only [energy,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      pow_le_pow_left₀ (size_nonneg ..) (ha i) 2)

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem Adjustment.add (h : Adjustment ν d X a) (g : Adjustment ν d Y b) :
    Adjustment ν d (X+Y) (a+b) := by
  obtain ⟨U,hu,rfl,ha⟩ := h
  obtain ⟨V,hv,rfl,hb⟩ := g
  exact ⟨_,hu.add hv,divergence_add ..,fun i =>
    (size_add hν (hu i) (hv i) _).trans (add_le_add (ha i) (hb i))⟩

theorem Adjustment.later (h : Adjustment ν d X a) (hk : d ≤ k) :
    Adjustment ν k X a := by
  obtain ⟨U,hu,rfl,ha⟩ := h
  exact ⟨U,hu,rfl,fun i =>
    (size_anti hν (hu i) (Nat.mul_le_mul_left _ hk)).trans (ha i)⟩

theorem Adjustment.of_update (hΛ : Interior Λ (gap d)) (hu : Ready U)
    (he : divergence U = X) (ha : 0 ≤ a)
    (hp : ∀ i, variance (gibbsAverage Λ (U i)) ν.toMeasure ≤ a^2) :
    Adjustment ν d X a :=
  ⟨U,hu,he,fun i => le_of_sq_le_sq ((prediction_bound hν hΛ (hu i)).trans (hp i)) ha⟩

omit hν in
theorem Adjustment.weaken (h : Adjustment ν d X a) (hab : a ≤ b) :
    Adjustment ν d X b := by
  obtain ⟨U,hu,rfl,ha⟩ := h
  exact ⟨U,hu,rfl,fun i => (ha i).trans hab⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
