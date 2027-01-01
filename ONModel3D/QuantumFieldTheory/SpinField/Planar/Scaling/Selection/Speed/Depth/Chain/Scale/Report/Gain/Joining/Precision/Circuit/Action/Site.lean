module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Exterior.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Tested

/-! Track the exact occupied input slots of a signed diagram operation, including its effect on every tested linear form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open Calibration
open scoped Classical

variable {I : Type} [DecidableEq I] {P : I → Type} [∀ i, MeasurableSpace (P i)]
    {U V W : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {S D : Finset I} {i : I}
    {a : (∀ j, N (P j)) → N U} {b : (∀ j, N (P j)) → N V}

set_option maxHeartbeats 900000

structure Uses (S : Finset I) (a : (∀ j, N (P j)) → N U) : Prop where
  only : ∀ x y, (∀ j ∈ S, x j = y j) → a x = a y
  test : ∀ x i, i ∈ S → ∀ T : N U →L[ℝ] ℝ, Tested T →
    Tested (fun z => T (a (update x i z)))

namespace Uses

theorem fixed (y : N U) : Uses (P := P) ∅ (fun _ => y) :=
  ⟨fun _ _ _ => rfl,fun _ _ h => (notMem_empty _ h).elim⟩

theorem slot (i : I) : Uses (P := P) {i} (fun x => x i) := by
  refine ⟨fun x y h => h i (mem_singleton_self _),?_⟩
  intro x j hj T ht
  obtain rfl := mem_singleton.mp hj
  simpa only [update_self] using ht

theorem off (ha : Uses S a) (hi : i ∉ S) (x : ∀ j, N (P j)) (z : N (P i)) :
    a (update x i z) = a x :=
  ha.only _ _ fun j hj => update_of_ne (fun he : j = i => hi (he ▸ hj)) _ _

theorem move (ha : Uses S a) (L : N U →L[ℝ] N V)
    (hL : ∀ T : N V →L[ℝ] ℝ, Tested T → Tested (T.comp L)) :
    Uses S (fun x => L (a x)) :=
  ⟨fun x y h => congrArg L (ha.only x y h),
    fun x i hi T ht => ha.test x i hi _ (hL T ht)⟩

theorem product (ha : Uses S a) (hb : Uses D b) (hd : Disjoint S D) :
    Uses (S ∪ D) (fun x => N.product (a x) (b x)) := by
  constructor
  · intro x y h
    rw [ha.only x y (fun _ hj => h _ (mem_union_left _ hj)),
      hb.only x y (fun _ hj => h _ (mem_union_right _ hj))]
  intro x i hi T ht
  rcases mem_union.mp hi with hi|hi
  · simp only [hb.off (disjoint_left.mp hd hi)]
    let L := T.comp (N.product.flip (b x))
    have hh : Tested L := by
      obtain ⟨f,hf⟩ := Parent.tested_left ht (b x)
      refine ⟨f,fun z => ?_⟩
      rw [show L = T.comp (N.product.flip (b x)) from rfl,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
      exact hf z
    simpa only [L,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
      using ha.test x i hi L hh
  simp only [ha.off (disjoint_left.mp hd.symm hi)]
  exact hb.test x i hi _ (Parent.tested_right ht (a x))

end Uses

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
