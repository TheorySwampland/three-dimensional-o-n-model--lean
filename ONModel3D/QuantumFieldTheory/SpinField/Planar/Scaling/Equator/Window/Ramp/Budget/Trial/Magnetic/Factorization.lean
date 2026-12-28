module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Prediction
import Mathlib.Tactic.FieldSimp

/-! # Conditioning first on an intermediate wall

Disjoint new angle records commute pointwise in the density.
Averaging the conditional law of an inner record therefore restores
its original likelihood. The same identity holds for the prediction
of each coordinate of a fresh magnetic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) {U J Z Q : Finset Site} (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample)

theorem fill_comm (h : Disjoint Z Q) (z : Pattern 2 Z) (x : Pattern 2 Q) :
    fill Q (fill Z (p,z),x) = fill Z (fill Q (p,x),z) := by
  refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) rfl
  by_cases hi : i ∈ Z
  · simp [fill,White.fill,fillRegion,hi,disjoint_left.mp h hi]
  simp [fill,White.fill,fillRegion,hi]

theorem nextDensity_comm (U J : Finset Site) (h : Disjoint Z Q)
    (z : Pattern 2 Z) (x : Pattern 2 Q) :
    nextDensity ν X U J D A p Z z *
        nextDensity ν X U (J ∪ Z) D A (fill Z (p,z)) Q x =
      nextDensity ν X U J D A p Q x *
        nextDensity ν X U (J ∪ Q) D A (fill Q (p,x)) Z z := by
  have hr (a b c : ℝ) (ha : 0 < a) : a / b * (c / a) = c / b := by
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ ha.ne']
  unfold nextDensity
  rw [hr _ _ _ (density_pos ..),hr _ _ _ (density_pos ..),fill_comm p h,
    show J ∪ Z ∪ Q = J ∪ Q ∪ Z by ac_rfl]

theorem average_nextDensity (hz : Z ⊆ U \ J) (h : Disjoint Z Q) (x : Pattern 2 Q) :
    (∫ z, nextDensity ν X U J D A p Z z *
        nextDensity ν X U (J ∪ Z) D A (fill Z (p,z)) Q x ∂reference 2 Z) =
      nextDensity ν X U J D A p Q x := by
  have hz' : Z ⊆ U \ (J ∪ Q) := fun i hi =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (hz hi)).1, fun hk => (mem_sdiff.mp (hz hi)).2
      ((mem_union.mp hk).resolve_right (disjoint_left.mp h hi))⟩
  simp_rw [nextDensity_comm ν X D A p U J h]
  rw [integral_const_mul,nextDensity_mass ν X U (J ∪ Q) D A (fill Q (p,x)) hz',mul_one]

theorem average_prediction (hz : Z ⊆ U \ J) (j : Tag) (i : Fin 2) :
    (∫ z, nextDensity ν X U J D A p Z z *
        prediction ν X U (J ∪ Z) D A (fill Z (p,z)) j i ∂reference 2 Z) =
      prediction ν X U J D A p j i :=
  (integral_split ν X D A p hz
    ((Relay.continuous_clipped i).comp (Relay.continuous_reading j.2.1 j.2.2))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
