module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Value

/-! Pass a common sign through the unrestricted scalar shell sum and through the weak annular integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open Annulus
open QFTInfra.Foundation (Point)
open scoped Classical

namespace Color

variable {J : Type} [CommRing J] [Algebra ℝ J]
    {r : ℝ} {E : Set (Point 2)} {x y : Point 2 → J}
    {a b : ℕ → J}

theorem sumOf_smul (hr : r*r = 1) (h : ∀ n, a n = r • b n) :
    sumOf a = r • sumOf b := by
  by_cases hb : ∃ z, Sums b z
  · obtain ⟨z,hz⟩ := hb
    rw [hz.eq]
    exact ((hz.real r).congr fun n => (h n).symm).eq
  have ha : ¬∃ z, Sums a z := by
    rintro ⟨z,hz⟩
    exact hb ⟨_,(hz.real r).congr fun n => by rw [h,smul_smul,hr,one_smul]⟩
  rw [sumOf,sumOf,dite_eq_right ha,dite_eq_right hb,smul_zero]

theorem total_smul {v : J} (h : ∀ᵐ p ∂volume.restrict E, x p = r • y p)
    (hy : Total E y v) : Total E x (r • v) := by
  intro μ
  have he : (fun p => μ (x p)) =ᵐ[volume.restrict E] fun p => r * μ (y p) := by
    filter_upwards [h] with p hp
    rw [hp,map_smul,smul_eq_mul]
  refine ⟨((hy μ).1.const_mul r).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,map_smul,smul_eq_mul,(hy μ).2]

theorem total_eq (hr : r*r = 1)
    (h : ∀ᵐ p ∂volume.restrict E, x p = r • y p) :
    total E x = r • total E y := by
  by_cases hb : ∃ z, Total E y z
  · obtain ⟨z,hz⟩ := hb
    rw [hz.eq]
    exact (total_smul h hz).eq
  have ha : ¬∃ z, Total E x z := by
    rintro ⟨z,hz⟩
    have he : ∀ᵐ p ∂volume.restrict E, y p = r • x p := by
      filter_upwards [h] with p hp
      rw [hp,smul_smul,hr,one_smul]
    exact hb ⟨_,total_smul he hz⟩
  rw [total,total,dite_eq_right ha,dite_eq_right hb,smul_zero]

end Color

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
