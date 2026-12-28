module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Factor

/-! Removing a set of still-critical bonds is exactly multiplication by
the usual critical deletion factor. The other couplings can vary from
edge to edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open XY.Current (internalBonds mem_internal)
open Thermal.Ring (inner radius)
open Thermal.Ring.Lattice (band coupling state)
open Wall (Geometry)

open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Angle (start stop)
open NonGaussian (betaChi)
open LayerBridge.Twist
open Ring.Endpoint (spin continuous_spin)

variable {Λ : Finset Site} {D : Finset LatticeBond} {J : LatticeBond → ℝ}

def erase (J : LatticeBond → ℝ) (D : Finset LatticeBond) (f : LatticeBond) : ℝ :=
  if f ∈ D then 0 else J f

theorem field_eq (Λ : Finset Site) (J : LatticeBond → ℝ) (a : ↥Λ → Circle) :
    field Λ J a = Real.exp (∑ f ∈ internalBonds Λ, J f * bondValue 2 f (spin Λ a)) := by
  rw [field, graphWeight, ← Finset.sum_coe_sort (internalBonds Λ)]
  refine congrArg Real.exp (Finset.sum_congr rfl fun f _ => ?_)
  obtain ⟨hx,hy⟩ := mem_internal.mp f.property
  simp only [bondValue_apply, spin, fillRegion, dite_eq_left hx, dite_eq_left hy, XY.inner_eq]
  rw [show XY.point ((XY.points ↥Λ).symm a ⟨f.val.1,hx⟩) = a ⟨f.val.1,hx⟩ from
    XY.point.apply_symm_apply _, show XY.point ((XY.points ↥Λ).symm a ⟨target f.val,hy⟩) =
      a ⟨target f.val,hy⟩ from XY.point.apply_symm_apply _]
  rfl

theorem field_erase (hD : D ⊆ internalBonds Λ) (hc : ∀ f ∈ D, J f = betaChi)
    (a : ↥Λ → Circle) :
    Door.tilt D (spin Λ a) * field Λ J a = field Λ (erase J D) a := by
  rw [field_eq, field_eq, Door.tilt, bondTilt_apply, ← Real.exp_add]
  apply congrArg Real.exp
  rw [neg_add_eq_sub, sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add,
    ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_congr rfl (g := fun f =>
      J f * bondValue 2 f (spin Λ a) - erase J D f * bondValue 2 f (spin Λ a)) ?_).trans
    (Finset.sum_subset hD ?_)
  · intro f hf
    rw [erase, ite_eq_left hf, zero_mul, sub_zero, hc f hf]
  · intro f _ hn
    rw [erase, ite_eq_right hn, sub_self]

theorem mean_erase (hD : D ⊆ internalBonds Λ) (hc : ∀ f ∈ D, J f = betaChi)
    (F : SpinConfiguration 2 → ℝ) :
    mean Λ J (fun σ => F σ * Door.tilt D σ) =
      mean Λ (erase J D) F * mean Λ J (Door.tilt D) := by
  have hp : 0 < ∫ a, field Λ (erase J D) a ∂XY.product ↥Λ :=
    total_pos (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _)
  simp only [mean, LayerBridge.Twist.average, mul_assoc, field_erase hD hc]
  rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']

theorem mean_nonneg (Λ : Finset Site) (J : LatticeBond → ℝ)
    {F : SpinConfiguration 2 → ℝ} (hp : ∀ σ, 0 ≤ F σ) : 0 ≤ mean Λ J F :=
  div_nonneg (integral_nonneg fun _ => mul_nonneg (hp _) (graphWeight_pos _ _ _ _).le)
    (integral_nonneg fun _ => (graphWeight_pos _ _ _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
