module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Record.Invariant

/-! Choose a shared transverse reflection on the test support when two crossings are absent. -/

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

namespace Group

theorem contact (hg : Grouping u 1 I U q z) (h : ¬ Double U I u 1)
    {x : Site} (hx : x ∈ I) : connected u 1 x (q x) := by
  rcases hg.front x hx with he | ⟨ha, hb⟩
  · exact he
  obtain ⟨hx', hy⟩ := mem_contacts.mp ha
  obtain ⟨hq, hy'⟩ := mem_contacts.mp hb
  exact of_not_not fun hn => h (Double.symm ⟨x, hx', q x, hq, hn, hy, hy'⟩)

theorem compatible (o : ↥Λ) (ha : A ⊆ Λ) (hg : Grouping u 1 I U q z)
    (h : ¬ Double U I u 1) {a : ↥Λ → Circle} (hk : sample Λ (kernel u) a ≠ 0) :
    Compatible (region Λ I) (lift o q) a := by
  intro j hj
  have he := matched o ha hk (contact hg h (mem_region.mp hj))
  rw [show index o j.val = j from Subtype.ext (index_val o j.property)] at he
  exact he

theorem vertical_record (ha : A ⊆ Λ) (hi : I ⊆ A) (hne : I.Nonempty)
    (u : BondState A) (h : ¬ Double U I u 1) :
    ∃ (q : ↥Λ → ↥Λ) (i : ↥Λ), i ∈ region Λ A ∧ (∀ j ∈ region Λ U, q j = i) ∧
      IsRecord (region Λ A) (region Λ I) (Angle.start Λ) (Angle.stop Λ)
        (fun _ => betaChi) q (sample Λ (kernel u)) := by
  obtain ⟨q, z, hg⟩ := grouping (V := U) (hne.mono hi) hi u 1
  let o : ↥Λ := ⟨z, ha hg.common⟩
  have hz : index o z = o := Subtype.ext (index_val o (ha hg.common))
  refine ⟨lift o q, o, mem_region.mpr hg.common, ?_, ?_, ?_, continuous_sample
    (continuous_kernel u), sample_depends ha (kernel_support u), fun _ => compatible o ha hg h,
    invariant o hg ha⟩
  · intro j hj
    rw [lift, hg.rim _ (mem_region.mp hj), hz]
  · intro j _
    rw [mem_region, lift, index_val o (ha (hg.maps _))]
    exact hg.maps _
  exact fun _ => kernel_nonneg _ _

end Group

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
