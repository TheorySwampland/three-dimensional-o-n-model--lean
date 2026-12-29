module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating

/-! Strong continuity of the two-copy operation along a common moving
configuration. Only the signed charge labels may differ between copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

variable {X : Type*} {l : Filter X} {z : Config 2 n} {w : X → Config 2 n}

abbrev Copies (K : Kernel 2) (Δ : ℝ) := Double.Space (Magnetic K Δ)

namespace Profile

variable (r : Profile K Δ)

def diagonal (s : ℝ) (q : Fin n → Bool) (hn : n ≤ 4) (z : Config 2 n) :
    Copies K Δ →L[ℝ] Copies K Δ :=
  Double.both (r.insert s q hn z) (r.insert s q hn z)

def mixture (s : ℝ) (q p : Fin n → Bool) (hn : n ≤ 4) (z : Config 2 n) :
    Copies K Δ →L[ℝ] Copies K Δ :=
  Double.mixed (r.insert s q hn z) (r.insert s p hn z)

theorem moving_diagonal (q : Fin n → Bool) (hn : n ≤ 4)
    (hw : ∀ᶠ x in l, Place s (w x)) (hz : Place s z) (ht : Tendsto w l (𝓝 z))
    (v : Copies K Δ) :
    Tendsto (fun i => r.diagonal s q hn (w i) v) l (𝓝 (r.diagonal s q hn z v)) := by
  obtain ⟨⟨C,hC⟩,ha⟩ := r.moving q hn hw hz ht
  refine Double.both_limit (C := C*C) ?_ ha ha v
  filter_upwards [hC] with i hi
  exact mul_le_mul hi hi (ContinuousLinearMap.opNorm_nonneg _)
    ((ContinuousLinearMap.opNorm_nonneg _).trans hi)

theorem moving_mixture (q p : Fin n → Bool) (hn : n ≤ 4)
    (hw : ∀ᶠ x in l, Place s (w x)) (hz : Place s z) (ht : Tendsto w l (𝓝 z))
    (v : Copies K Δ) :
    Tendsto (fun i => r.mixture s q p hn (w i) v) l (𝓝 (r.mixture s q p hn z v)) := by
  obtain ⟨⟨C,hC⟩,ha⟩ := r.moving q hn hw hz ht
  obtain ⟨⟨D,hD⟩,hb⟩ := r.moving p hn hw hz ht
  refine Double.mixed_limit (C := C*D) ?_ ha hb v
  filter_upwards [hC,hD] with i hi hj
  exact mul_le_mul hi hj (ContinuousLinearMap.opNorm_nonneg _)
    ((ContinuousLinearMap.opNorm_nonneg _).trans hi)

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
