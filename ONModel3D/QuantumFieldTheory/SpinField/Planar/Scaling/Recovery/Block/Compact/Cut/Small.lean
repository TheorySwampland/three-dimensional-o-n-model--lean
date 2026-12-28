module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Separated
import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pair

/-! A capacity estimate independent of the ambient volume. Only bonds
meeting the first support can contribute to the energy of its indicator. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed.Construction.WallGate.Angle
open XY.Current (internalBonds)

theorem small {D S T V : Finset Site} (hd : Disjoint S T) (hs : S ⊆ V) :
    UniformCross D S T ((incidentBonds V).card * betaChi) := by
  let f := supported D S 1
  intro t _
  refine (Stiffness.Slab.kernel_capacity (N := 2) (i := 0) (j := 1)
    (u := start D) (v := stop D) (J := fun _ => betaChi)
    (f := supported D S t) (g := supported D T t) (r := f)
    (by decide) (fun _ => betaChi_pos.le) ?_ ?_).trans ?_
  · intro x
    by_cases hx : x.val ∈ S <;> simp [f, supported, hx]
  · intro x
    by_cases hx : x.val ∈ S
    · simp [supported, Finset.disjoint_left.mp hd hx]
    · simp [f, supported, hx]
  let b (e : ↥(internalBonds D)) := e.val ∈ incidentBonds V
  let U := Finset.univ.filter b
  have hc : U.card ≤ (incidentBonds V).card := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
    exact fun _ h => (Finset.mem_filter.mp h).2
  have he (e : ↥(internalBonds D)) :
      betaChi * (f (start D e) - f (stop D e))^2 ≤ if b e then betaChi else 0 := by
    by_cases hx : e.val.1 ∈ S
    · have hb : b e := mem_incident.mpr (.inl (hs hx))
      by_cases hy : target e.val ∈ S <;>
        simp [f, supported, start, stop, hx, hy, hb, betaChi_pos.le]
    by_cases hy : target e.val ∈ S
    · have hb : b e := mem_incident.mpr (.inr (hs hy))
      simp [f, supported, start, stop, hx, hy, hb]
    simp only [f, supported, start, stop, ite_eq_right hx, ite_eq_right hy, sub_zero,
      zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact ite_nonneg betaChi_pos.le le_rfl
  refine (Finset.sum_le_sum fun e _ => he e).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) betaChi_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut
end
