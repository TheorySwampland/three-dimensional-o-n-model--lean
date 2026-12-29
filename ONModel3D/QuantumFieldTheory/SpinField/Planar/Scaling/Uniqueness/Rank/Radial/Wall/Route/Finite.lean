module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Move

/-! Uniform one-step propagation of a covariance in the original,
unheated free graph. Both orientations of the new edge are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route

open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Thermal Thermal.Heat
open Thermal.Bond.Single.Germ
open NonGaussian (betaChi)
open Filter MeasureTheory
open scoped Topology

variable {β δ : ℝ}

private theorem collect {Z U x y a b z : ℝ} (hZ : 0 < Z) (hU : 0 ≤ U)
    (hx : 0 ≤ x) (hy : y ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < δ) (hs : z ≤ Z * (U*x^(1-δ))) (he : Z * (a+b) ≤ 2*(z+Z*y)) :
    let m := 2 * (U+1) * (x^(1-δ) + y^(1-δ))
    a ≤ m ∧ b ≤ m := by
  intro m
  have h₁ := Real.self_le_rpow_of_le_one hy.1 hy.2 (sub_le_self 1 hd.le)
  have h₂ := Real.rpow_nonneg hx (1-δ)
  have h₃ := mul_nonneg hU (hy.1.trans h₁)
  have h₄ : a+b ≤ 2*(U*x^(1-δ) + y) := by
    apply le_of_mul_le_mul_left _ hZ
    exact he.trans ((mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) zero_le_two).trans_eq
      (by ring))
  have hm : a+b ≤ m := by
    unfold m
    linarith only [h₁,h₂,h₃,h₄]
  exact ⟨(le_add_of_nonneg_right hb).trans hm,(le_add_of_nonneg_left ha).trans hm⟩

theorem finite (hβ : 0 < β) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ FiniteStep β δ C := by
  classical
  obtain ⟨H,hH,hm⟩ := large hβ hd
  let U := 2 * (Real.exp (H-β) ^ 2)^δ
  have hU : 0 < U := by unfold U; positivity
  refine ⟨2*(U+1),by positivity,?_⟩
  intro I E _ _ q p r i
  let A : E → ℝ := fun _ => β
  have hA : ∀ j, 0 ≤ A j := fun _ => hβ.le
  exact collect (sq_pos_of_pos (XY.partition_pos q A 1)) hU.le
    (mark_mem q hA p r).1 (mark_mem q hA p (q i))
    (mark_mem q hA p (r*q i)).1 (mark_mem q hA p (r/q i)).1 hd
    (shifted q p r i hβ hd hd' hH hm) (extend q hA p r i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route
end
