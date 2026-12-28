module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! The original window tests are Borel even before marking. Split
the tail space into the zero and nonzero sets of the normalizing
square root. On each piece every normalized word is continuous. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked

open Critical Filter Collision TopologicalSpace QFTInfra.Foundation
open FirstZero.Return (Tail)
open Return (Schedule Family normalized)
open Return.Recurrence (Index selected test window)
open Reheat (profile)
open scoped Topology

variable {F : Tail → FieldLaw 2} {D : ℝ} {s : Schedule D}

private theorem closed_test (hF : Family s F) {A : Set Tail}
    (hs : Continuous (fun U : A => (Real.sqrt (profile (F U.val) 1))⁻¹)) (i : Index) :
    IsClosed ((Subtype.val : A → Tail) ⁻¹' selected F i) := by
  have hc (f g : List RealTest) : Continuous (fun U : A => moment (normalized (F U.val)) f g) := by
    have ht : Continuous (fun U : A => moment (F U.val) f g) := by
      refine continuous_iff_continuousAt.mpr fun U => ?_
      exact tendsto_moment (hF.tendsto (continuous_subtypeVal.tendsto U)) f g
    simp only [normalized,moment_map_smul]
    exact ((Complex.continuous_ofReal.comp hs).pow _).mul ht
  obtain ⟨k,a,b,n,l,m⟩ := i
  simp only [selected,window,Set.preimage_iInter]
  refine isClosed_iInter fun f => isClosed_iInter fun g =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_le ((hc _ _).dist continuous_const) continuous_const

theorem measurable_test (hF : Family s F) (i : Index) :
    @Measurable Tail ℝ (borel Tail) _ (test F i) := by
  let : MeasurableSpace Tail := borel Tail
  let : BorelSpace Tail := ⟨rfl⟩
  let t := fun U : Tail => Real.sqrt (profile (F U) 1)
  let A := {U : Tail | t U = 0}
  have ht : Continuous t := hF.continuous_profile_one.sqrt
  have ha : MeasurableSet A := (isClosed_eq ht continuous_const).measurableSet
  have hu : Continuous (fun U : A => (t U.val)⁻¹) :=
    continuous_const.congr fun U => (congrArg Inv.inv (show t U.val = 0 from U.property)).symm
  have hv : Continuous (fun U : ↥(Aᶜ) => (t U.val)⁻¹) :=
    (ht.comp continuous_subtypeVal).inv₀ fun U => U.property
  have h₁ := MeasurableSet.subtype_image ha (closed_test hF hu i).measurableSet
  have h₂ := MeasurableSet.subtype_image ha.compl (closed_test hF hv i).measurableSet
  rw [Subtype.image_preimage_coe] at h₁ h₂
  apply measurable_const.indicator
  rw [← Set.univ_inter (selected F i), ← Set.union_compl_self A, Set.union_inter_distrib_right]
  exact h₁.union h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked
