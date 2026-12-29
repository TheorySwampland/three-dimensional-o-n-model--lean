module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond.Isometry

/-! Angular cap and endpoint forms transport along the two null motions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open MeasureTheory Set
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Geometry.Cone (vertical)
open UniqueCFT.Geometry.Sector (cone)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} (K : Kinematics G) (H : Vacuum.Shift G) {a b : ℝ}

private theorem recenter_resolvent (h : 0 < a+b) (x : E) {t : ℝ} (ht : 0 < t) :
    resolvent (physicalDiamond G a b) x t =
      resolvent (Vacuum.network G (cone (vertical (a+b)))) (recenter K H a x) t := by
  let U := recenter K H a
  let D := physicalDiamond G a b
  let L := Vacuum.network G (cone (vertical (a+b)))
  have he (y : E) : y ∈ D ↔ U y ∈ L := recenter_mem K H h y
  have hf : ∀ y ∈ D, U y ∈ L := fun y hy => (he y).mp hy
  have hb : ∀ y ∈ L, U.symm y ∈ D := fun y hy =>
    (he (U.symm y)).mpr (by rwa [U.apply_symm_apply])
  change resolvent D x t = resolvent L (U x) t
  refine le_antisymm (resolvent_mono (V := U.toLinearIsometry) hf x ht) ?_
  have hi := resolvent_mono (V := U.symm.toLinearIsometry) hb (U x) ht
  change resolvent L (U x) t ≤ resolvent D (U.symm (U x)) t at hi
  rwa [U.symm_apply_apply] at hi

theorem recenter_form (h : 0 < a+b) (x : E) :
    form (physicalDiamond G a b) x =
      verticalForm (Vacuum.network G) (recenter K H a x) (a+b) := by
  unfold verticalForm height form
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => recenter_resolvent K H h x ht

theorem recenter_finiteForm (h : 0 < a+b) (x : E) :
    FiniteForm (physicalDiamond G a b) x ↔
      FiniteForm (Vacuum.network G (cone (vertical (a+b)))) (recenter K H a x) :=
  integrableOn_congr_fun (fun _ ht => recenter_resolvent K H h x ht) measurableSet_Ioi

include K H in
theorem recenter_standard (h : 0 < a+b)
    (hs : Standard (Vacuum.network G (cone (vertical (a+b))))) : Standard (physicalDiamond G a b) := by
  let U := recenter K H a
  apply hs.transport (U := U.symm)
  intro y
  have he : U.symm y ∈ physicalDiamond G a b ↔
      U (U.symm y) ∈ Vacuum.network G (cone (vertical (a+b))) := recenter_mem K H h _
  rw [U.apply_symm_apply] at he
  exact he.symm

theorem recenter_caps (hc : Chart (Vacuum.network G)) {x : E} {e : ℝ}
    (hz : Constants (Vacuum.network G) (recenter K H a x))
    (hs : Supports (Vacuum.network G) (recenter K H a x) (a+1) e) :
    Smearing (verticalForm (Vacuum.network G) (recenter K H a x)) (a+1) e ∧
      ∀ b : ℝ, 1 < b → Endpoint (physicalDiamond G a b) x ∧
        form (physicalDiamond G a b) x =
          verticalForm (Vacuum.network G) (recenter K H a x) (a+b) := by
  refine ⟨(hc.disk hz hs).smearing,fun b hb => ?_⟩
  have hle : a+1 ≤ a+b := add_le_add_right hb.le a
  have hp := hs.positive.trans_le hle
  have hv := hc.vertical_endpoint hs hle
  exact ⟨⟨recenter_standard K H hp hv.standard,(recenter_finiteForm K H hp x).mpr hv.finite⟩,
    recenter_form K H hp x⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
