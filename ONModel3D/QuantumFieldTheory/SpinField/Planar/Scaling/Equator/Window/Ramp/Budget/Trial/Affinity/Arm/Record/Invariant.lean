module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Likelihood
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Restriction

/-! Preserve the full transverse record and internal energy under grouped reflections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open StatisticalMechanics PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap.Arm (BondState connected kernel kernel_nonneg continuous_kernel kernel_support)
open NonGaussian (betaChi)

open Stress.Fixed.Gap.Arm.Uncolored
open Thermal.Exclusion.Delete.Single (Grouping grouping mem_contacts)
open XY.Current (internalBonds mem_internal)

variable {Λ A U I : Finset Site} {u : BondState A} {q : Site → Site} {z : Site}

open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

namespace Group

variable (o : ↥Λ)

theorem vertical (h : Grouping u 1 I U q z) (ha : A ⊆ Λ)
    (a : ↥Λ → Circle) (r : ↥Λ → Bool) (e : ↥(internalBonds A)) (he : u 1 e = true) :
    value o (flip (lift o q) r a) 1 e.val = value o a 1 e.val := by
  obtain ⟨hx, hy⟩ := mem_internal.mp e.property
  have hc : connected u 1 e.val.1 (target e.val) :=
    Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩
  simp only [value, Stress.Fixed.Gap.Arm.Uncolored.flip, coord_one, im_reflect, lift_index o q (ha hx),
    lift_index o q (ha hy), h.linked _ hx _ hy hc]
  cases hb : r (index o (q (target e.val))) <;> simp [sign]

theorem edge (h : Grouping u 1 I U q z) (ha : A ⊆ Λ)
    (a : ↥Λ → Circle) (r : ↥Λ → Bool) (e : ↥(internalBonds A)) :
    let b := flip (lift o q) r a
    probability (u 1 e) (value o b 1 e.val) *
        Real.exp (betaChi * (value o b 0 e.val + value o b 1 e.val)) =
      probability (u 1 e) (value o a 1 e.val) *
        Real.exp (betaChi * (value o a 0 e.val + value o a 1 e.val)) := by
  dsimp only
  rw [value_horizontal]
  cases he : u 1 e
  · rw [closed_weight, closed_weight, value_vertical_abs]
  · rw [vertical o h ha a r e he]

theorem inside_weight (ha : A ⊆ Λ) :
    graphWeight (Angle.start Λ) (Angle.stop Λ)
        (inside (region Λ A) (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi)) =
      graphWeight (first o) (last o)
        (inside (region Λ A) (first o) (last o) (XY.freeCoupling betaChi Λ Λ)) := by
  have he : inside (region Λ A) (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi) =
      Hole.kept Λ A := by
    funext e
    simp only [inside, mem_region]
    rfl
  rw [he, Hole.kept_weight o ha, inside_freeCoupling o ha (Finset.Subset.refl _)]
  rfl

theorem invariant (h : Grouping u 1 I U q z) (ha : A ⊆ Λ)
    (a : ↥Λ → Circle) (r : ↥Λ → Bool) :
    let W := graphWeight (Angle.start Λ) (Angle.stop Λ)
      (inside (region Λ A) (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi))
    sample Λ (kernel u) (flip (lift o q) r a) * W (flip (lift o q) r a) =
      sample Λ (kernel u) a * W a := by
  rw [inside_weight o ha]
  dsimp only
  rw [likelihood_product o ha (Finset.Subset.refl _),
    likelihood_product o ha (Finset.Subset.refl _)]
  refine Finset.prod_congr rfl fun e _ => ?_
  exact congrArg₂ (· * ·)
    (congrArg (probability (u 0 e)) (value_horizontal o _ a r e.val)) (edge o h ha a r e)

end Group

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
