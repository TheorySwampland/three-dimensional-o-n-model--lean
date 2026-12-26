module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Free
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark.Grid
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Lattice

/-! One finite volume suffices for all marked sites. Its paired
measure retains the four-point mass bound and supplies the required
third moment before taking any limit in the separation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark

open NonGaussian NonGaussian.Bridge Scaling.Collision MeasureTheory Filter
open Bridge.Arm (retract retract_val)
open Bridge.Occupation (time)

theorem exposure (ρ : Fusion.Slope) {ν : State} (hν : IsFreeBoundaryState betaChi ν) :
    Exposure ρ ν := by
  intro x t u v Y r L hL hc ε hε
  have he : ∀ᶠ Λ : Finset Site in atTop, ∀ y ∈ Y,
      excess ν x t u v y ≤ finiteExcess Λ x t u v y + ε := by
    refine (eventually_all_finset Y).mpr fun y _ => ?_
    filter_upwards [(tendsto_finiteExcess hν x t u v y).eventually_const_lt
      (sub_lt_self _ hε)] with Λ h
    exact sub_le_iff_le_add.mp h.le
  obtain ⟨Λ,hΛ,hY,hl⟩ := ((eventually_ge_atTop ({0,x,t,u,v} : Finset Site)).and
    ((eventually_ge_atTop Y).and he)).exists
  let X : ↥Λ := ⟨x,hΛ (by simp)⟩
  let T : ↥Λ := ⟨t,hΛ (by simp)⟩
  let U : ↥Λ := ⟨u,hΛ (by simp)⟩
  let V : ↥Λ := ⟨v,hΛ (by simp)⟩
  let j := retract (Λ := Λ) (show (0 : Site) ∈ Λ from hΛ (by simp))
  have hj (y : Site) (hy : y ∈ Y) : (j y).val = y := retract_val _ (hY hy)
  refine ⟨History ↥Λ, inferInstance, paired (freeGraph Threshold.betaChi_pos.le Λ) X T U V,
    inferInstance, fun y => time (j y), bound hν X T U V, ?_, grid hν X T U V j hj hL hc⟩
  intro y hy
  have hb := lower X T U V (j y)
  rw [hj y hy] at hb
  exact (hl y hy).trans (add_le_add_left hb _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Mark
