module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Result

/-!
# Radial differences for the magnetic scaling law

The finite list of shifts depends only on the scaling weight and
the desired order of decay. The same list works on every trajectory,
also after a bounded linear measurement at the separating sphere.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial Fixed.Construction
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a L h r : ℝ}

structure Controls (s : Finset ℝ) (K : Kernel 2) (Δ a L : ℝ) : Prop where
  zero : 0 ∈ s
  nonneg : ∀ d ∈ s, 0 ≤ d
  bound : ∀ {r : ℝ} {u : ℝ → Space (magneticExtension K) Δ},
    Expansion.Propagates (magneticExtension K) Δ a r u →
      ∀ h : ℝ, 0 < h → h * 2 ^ s.card ≤ r →
        ‖cancel s u h‖ ≤ price s.toList L * ‖u r‖ * (h / r) ^ L

theorem controls (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (a L : ℝ) (hp : 0 ≤ a + L) : ∃ s : Finset ℝ, Controls s K Δ a L := by
  have hc := magneticExtension_conformal hν hS h
  have ho := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hc
  obtain ⟨s,hz,hs,he⟩ := Expansion.finite_powers hc ho a L hp
    (Visible.Volume.finite hν hS h ht (a + L))
  refine ⟨s,hz,hs,?_⟩
  intro r u hu t hpos htr
  obtain ⟨v,hv⟩ := he hu
  refine (norm_cancel s (u := u) (L := L) (C := ‖u r‖ / r ^ L) v hpos htr ?_).trans_eq ?_
  · intro x hx hxr
    refine (hv x hx hxr).trans_eq ?_
    rw [Real.div_rpow hx.le hu.positive.le]
    ring
  · rw [Real.div_rpow hpos.le hu.positive.le]
    ring

theorem Controls.measure {s : Finset ℝ} (hs : Controls s K Δ a L)
    {u : ℝ → Space (magneticExtension K) Δ}
    (hu : Expansion.Propagates (magneticExtension K) Δ a r u)
    (T : Space (magneticExtension K) Δ →L[ℝ] E) (hh : 0 < h) (hr : h * 2 ^ s.card ≤ r) :
    ‖cancel s (T ∘ u) h‖ ≤ ‖T‖ * (price s.toList L * ‖u r‖ * (h / r) ^ L) := by
  rw [← map_cancel]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hs.bound hu h hh hr) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference
end
