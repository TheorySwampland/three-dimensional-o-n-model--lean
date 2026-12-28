module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Hilbert
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.InnerProductSpace.Dual

/-! A continuous linear functional on the true second-moment
space is detected by finite word indicators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open MeasureTheory Reading Reference
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {g : Hilbert q}

theorem local_integral (hg : ∀ S x, ⟪(Hilbert.tests q).word S x,g⟫ = 0)
    {B : Set (Site → A)} (hb : B ∈ measurableCylinders (fun _ : Site => A)) :
    ∫ x in B, g x ∂q.toMeasure = 0 := by
  obtain ⟨S,D,_,rfl⟩ := (mem_measurableCylinders B).mp hb
  have he : cylinder S D = ⋃ x : D, event S x.val := by
    ext y
    simp only [cylinder,event,Set.mem_preimage,Set.mem_iUnion,Set.mem_singleton_iff]
    exact ⟨fun hy => ⟨⟨_,hy⟩,rfl⟩,fun ⟨x,hx⟩ => hx.symm ▸ x.property⟩
  have hd : Pairwise (Function.onFun Disjoint (fun x : D => event S x.val)) := by
    intro x y hxy
    refine Set.disjoint_left.mpr fun z hx hy => ?_
    exact hxy (Subtype.ext ((show S.restrict z = x.val from hx).symm.trans hy))
  rw [he,integral_iUnion (fun _ => measurable_event _ _) hd
    ((Lp.memLp g).integrable (by norm_num)).integrableOn]
  have hz (x : D) : ∫ z in event S x.val, g z ∂q.toMeasure = 0 :=
    (L2.inner_indicatorConstLp_one (measurable_event S x.val)
      (measure_ne_top q.toMeasure _) g).symm.trans (hg S x.val)
  simp [hz]

theorem total_vector (hg : ∀ S x, ⟪(Hilbert.tests q).word S x,g⟫ = 0) : g = 0 := by
  have hi := (Lp.memLp g).integrable (by norm_num)
  have hz : ∫ x, g x ∂q.toMeasure = 0 := by
    simpa using local_integral hg (cylinder_mem_measurableCylinders (α := fun _ : Site => A)
      ∅ Set.univ MeasurableSet.univ)
  have hall (U : Set (Site → A)) (hu : MeasurableSet U) : ∫ x in U, g x ∂q.toMeasure = 0 := by
    induction U,hu using MeasurableSpace.induction_on_inter
        (generateFrom_measurableCylinders (α := fun _ : Site => A)).symm
        isPiSystem_measurableCylinders with
    | empty => simp
    | basic _ h => exact local_integral hg h
    | compl D h ih =>
      have he := integral_add_compl h hi
      rwa [ih,zero_add,hz] at he
    | iUnion D hd hD ih =>
      rw [integral_iUnion hD hd hi.integrableOn]
      simp [ih]
  apply Lp.ext
  exact (Lp.ae_eq_zero_of_forall_setIntegral_eq_zero g (by norm_num) (by norm_num)
    (fun _ _ _ => hi.integrableOn) (fun U hu _ => hall U hu)).trans
    (Lp.coeFn_zero ℝ 2 q.toMeasure).symm

theorem total {F : Hilbert q →L[ℝ] ℝ} (h : ∀ S x, F ((Hilbert.tests q).word S x) = 0) :
    F = 0 := by
  apply (InnerProductSpace.toDual ℝ (Hilbert q)).symm.injective
  rw [map_zero]
  apply total_vector
  intro S x
  rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
  exact h S x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
