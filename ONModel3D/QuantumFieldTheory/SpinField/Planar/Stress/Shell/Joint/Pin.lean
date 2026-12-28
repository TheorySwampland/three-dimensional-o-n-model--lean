module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Weight

/-!
# Reading a signed density through an interface

Only the exterior factor is required to be positive. The factor on
the source side can contain a signed insertion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Joint

variable {I : Type} [Fintype I] [DecidableEq I] {S T O : Finset I}
    {V W F G H : Table I}

theorem reads_given (S T : Finset I) (V : Table I) (a : I → Circle) :
    Reads (given S T V a) T := by
  intro z w he
  rw [given, given, pinned_congr T V he]
  congr 1
  apply pinned_congr
  intro i hi
  by_cases hs : i ∈ S
  · simp only [fixAngles, ite_eq_left hs]
  · simp only [fixAngles, ite_eq_right hs]
    exact he i ((Finset.mem_union.mp hi).resolve_left hs)

theorem reads_source (S T : Finset I) (V : Table I) (b : I → Circle) :
    Reads (fun a => given S T V a b) S := by
  intro z w he
  dsimp only
  rw [given, given]
  congr 1
  apply pinned_congr
  intro i _
  by_cases hs : i ∈ S <;> simp [fixAngles, hs, he]

theorem signed_pin {R : Table I} (hs : S ⊆ O) (hd : Disjoint O T)
    (hv : Positive V) (hr : Continuous R)
    (hi : Reads V (O ∪ T)) (ho : ∀ z w, (∀ i ∉ O, z i = w i) → R z = R w)
    (a : I → Circle) :
    pinned S (fun z => V z * R z) a =
      ∫ b, given S T V a b * (V b * R b) ∂XY.product I := by
  have hst := hd.mono_left hs
  have h := hv.cont.fun_mul hr
  rw [pinned_integral hst h, ← integral_pinned T h
    (continuous_given S T hv.cont hv.pos a) (reads_given S T V a)]
  refine integral_congr_ae (.of_forall fun b => ?_)
  have hout : pinned (S ∪ T) R (fixAngles S a b) = pinned T R b := by
    rw [← pinned_twice hst hr]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [fixAngles_comm hst]
    exact ho _ _ fun i h => ite_eq_right (mt (@hs i) h)
  dsimp only
  rw [pinned_split (O := O) Finset.subset_union_right hv.cont hr (fun _ => rfl) hi ho,
    hout, pinned_split (O := O) (Finset.Subset.refl T) hv.cont hr (fun _ => rfl) hi ho,
    ← mul_assoc, given_mul S T hv.cont hv.pos]
  rfl

theorem test_given {R : Table I} (hs : S ⊆ O) (hd : Disjoint O T)
    (hv : Positive V) (hr : Continuous R) (hW : Continuous W)
    (hi : Reads V (O ∪ T)) (ho : ∀ z w, (∀ i ∉ O, z i = w i) → R z = R w)
    (he : ∀ z, W z = V z * R z) (hf : Continuous F)
    (ho' : ∀ z w, (∀ i ∉ O, z i = w i) → F z = F w)
    (hh : Continuous H) (hu : Reads H S) :
    average W (fun z => F z * H z) =
      ∫ a, H a * average W (fun b => F b * given S T V a b) ∂XY.product I := by
  have hp (a : I → Circle) : pinned S (fun z => F z * W z) a =
      ∫ b, F b * given S T V a b * W b ∂XY.product I := by
    have h := signed_pin hs hd hv (hf.fun_mul hr) hi
      (fun _ _ hzw => congrArg₂ (· * ·) (ho' _ _ hzw) (ho _ _ hzw)) a
    simpa only [he, mul_assoc, mul_left_comm, mul_comm] using h
  simp only [average, ← mul_div_assoc, integral_div]
  congr 1
  have ht := (integral_pinned S (hf.fun_mul hW) hh hu).symm
  simp only [hp] at ht
  simpa only [mul_assoc, mul_left_comm, mul_comm] using ht

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
