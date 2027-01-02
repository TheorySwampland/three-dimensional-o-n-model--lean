module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Linarith

/-! Beyond a fixed radius the translated source misses the template and inverts into any prescribed neighbourhood of the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open QFTInfra.Foundation (Point radius)
open Selection.Letter.Period.Magnetic.Short (Cloud)
open Current.Multiple (norm_le_radius)
open scoped Classical

variable {q : ℕ} {δ : ℝ}

theorem away_from_pole (x : Cloud q) (t : Point 2) (hδ : 0 < δ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ y : Point 2, R ≤ QFTInfra.Foundation.radius y →
      y ∉ Set.range x ∧ y ≠ t ∧ ‖UniqueCFT.Kelvin.inv (y-t)‖ < δ ∧
      (QFTInfra.Foundation.radius (y-t))⁻¹ ≤ 2 * (QFTInfra.Foundation.radius y)⁻¹ := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i => QFTInfra.Foundation.radius (x i))).bddAbove
  refine ⟨max 1 (max (B+1) (2*(max (QFTInfra.Foundation.radius t) δ⁻¹+1))),le_max_left ..,fun y hy => ?_⟩
  have h₁ := (max_le_iff.mp hy).1
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp (max_le_iff.mp hy).2
  have h₄ := Network.Mobius.radius_sub_le y t 0
  rw [sub_zero,sub_zero] at h₄
  have h₅ : QFTInfra.Foundation.radius y / 2 ≤ QFTInfra.Foundation.radius (y-t) := by
    linarith only [h₃,h₄,le_max_left (QFTInfra.Foundation.radius t) δ⁻¹]
  have hd : δ⁻¹ < QFTInfra.Foundation.radius (y-t) := by
    linarith only [h₃,h₅,le_max_right (QFTInfra.Foundation.radius t) δ⁻¹]
  have hn : y ≠ t := by
    intro he
    rw [he] at h₃
    linarith only [h₃,le_max_left (QFTInfra.Foundation.radius t) δ⁻¹,inv_pos.mpr hδ,le_max_right (QFTInfra.Foundation.radius t) δ⁻¹]
  refine ⟨?_,hn,?_,?_⟩
  · rintro ⟨i,rfl⟩
    linarith only [h₂,show QFTInfra.Foundation.radius (x i) ≤ B from hB ⟨i,rfl⟩]
  · refine (norm_le_radius _).trans_lt ?_
    have hi : QFTInfra.Foundation.radius (UniqueCFT.Kelvin.inv (y-t)) =
        (QFTInfra.Foundation.radius (y-t))⁻¹ := UniqueCFT.Kelvin.radius_inv (sub_ne_zero.mpr hn)
    rw [hi]
    simpa only [one_div,inv_inv] using one_div_lt_one_div_of_lt (inv_pos.mpr hδ) hd
  have hp : 0 < QFTInfra.Foundation.radius y := zero_lt_one.trans_le h₁
  have hu := one_div_le_one_div_of_le (half_pos hp) h₅
  rw [one_div,one_div,inv_div,div_eq_mul_inv] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
