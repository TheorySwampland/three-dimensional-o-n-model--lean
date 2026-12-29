module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Even.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Definition

/-!
# Two angular inputs for a bounded scalar reading

Deleting the upper half changes the marginal at the lower block.
The one-ended bound controls this change, while the two-ended bound
controls the response to the reflected block.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Even

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Even
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory NonGaussian WallGate
open XY.Current (internalBonds mem_internal internal_mono)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {β : ℝ}

namespace Half

open Stress.Fixed.Construction.Displacement.Even.Half

variable (D : Half) {r : ℕ} {M y : ℝ} {X : Observable}

theorem covariance_bound [Coupling β] (hb : box r ⊆ D.left) (hd : Disjoint (box r) D.upper)
    (hu : Angle.UniformCross D.full (box r) D.upper y)
    (hc : Angle.UniformCross D.full (box r) ((box r).image D.flip) (y^2))
    (hy : 0 ≤ y) (hy' : y ≤ 1/4)
    (hX : Continuous X) (hs : DependsOn X (box r : Set Site))
    (hi : Signed X) (hm : ∀ σ, |X σ| ≤ M) :
    (∫ σ, X σ * D.turn X σ ∂(Half.law D β).toMeasure) - (∫ σ, X σ ∂(Half.law D β).toMeasure)^2 ≤
      (20 * y^2 * M)^2 := by
  have hl : DependsOn X (D.left : Set Site) := by
    intro σ τ h
    exact hs fun _ hh => h _ (hb hh)
  let o : ↥D.full := ⟨0, D.left_full (hb (Displacement.origin_mem _))⟩
  let T := region D.left D.face
  have hf : Continuous (sample D.left X) := continuous_sample hX
  have hZ := total_pos (continuous_siteWeight (β := β) D.full) (graphWeight_pos _ _ _)
  rw [(Half.integral_pair D) o hX hl, (Half.integral_left D) o hX hl]
  rw [(Half.partition D)] at hZ
  refine (covariance_le T β hf (continuous_siteWeight _) hZ).trans ?_
  rw [← (Half.partition D)]
  refine (Half.centered_bound (β := β) D) hb hd hu hc hy hy' hf ?_ (sample_neg hi hl)
      (sample_inv hi hl)
    (fun _ => hm _)
  exact fun {_ _} h => sample_depends hb hs _ _ h

theorem finite_bound [Coupling β] {σ C K : ℝ} (hp : Thin.PowerOne σ C K)
    (hq : Thin.PowerCross σ C K)
    (hσ : 0 < σ) (hC : 0 < C)
    (hb : box r ⊆ D.left) (hr : 1 ≤ r) (hs : r < D.h) (hk : K*r ≤ D.h)
    (hy : max C 1 * ((r:ℝ)/D.h)^σ ≤ 1/4)
    (hX : Continuous X) (hf : DependsOn X (box r : Set Site))
    (hi : Signed X) (hm : ∀ ω, |X ω| ≤ M) :
    (∫ ω, X ω * D.turn X ω ∂(Half.law D β).toMeasure) - (∫ ω, X ω ∂(Half.law D β).toMeasure)^2 ≤
      (20 * (max C 1 * ((r:ℝ)/D.h)^σ)^2 * M)^2 := by
  have hh : 0 < (D.h : ℝ) := by exact_mod_cast (by omega : 0 < D.h)
  refine (Half.covariance_bound (β := β) D) hb (D.disjoint_upper hs) ?_ ?_
      (by positivity) hy hX hf hi hm
  · have hu := hp r D.h hr hk 0 D.full (box r) D.upper
      (fun _ hx => by simpa only [sub_zero] using Critical.mem_box_norm.mp hx)
      (fun _ hx => by simpa only [sub_zero] using D.upper_norm hx)
    exact fun t ht => (hu t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hz : box r ⊆ move 0 (box r) := fun x hx => by simpa using (mem_move 0 x).mpr hx
    have hc := hq r r hr hr 0 (D.flip 0) (by rw [max_self]; exact hk.trans D.flip_far)
      D.full (box r) _ hz (D.flip_move r)
    have hl := Real.rpow_le_rpow (by positivity : 0 ≤ (r:ℝ)/dist 0 (D.flip 0))
      (div_le_div_of_nonneg_left (Nat.cast_nonneg r) hh D.flip_far) hσ.le
    intro t ht
    refine (hc t ht).trans ?_
    rw [mul_assoc, ← sq, mul_pow]
    exact mul_le_mul ((le_max_left C 1).trans (le_self_pow₀ (le_max_right _ _) (by decide)))
      (pow_le_pow_left₀ (by positivity) hl _) (by positivity) (by positivity)

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Even
end
