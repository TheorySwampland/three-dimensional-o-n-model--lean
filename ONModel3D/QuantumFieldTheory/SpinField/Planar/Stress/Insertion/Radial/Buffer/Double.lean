module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer.Row

/-! # Uniform row bounds on both sides of the reflection sphere -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {Δ : ℝ} {a : Word} {b : Fin a.length → ℝ}

def price (Δ : ℝ) : ℝ := 1 + 6 * cost Δ

theorem price_one_le (Δ : ℝ) : 1 ≤ price Δ :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (cost_pos Δ).le)

theorem price_pos (Δ : ℝ) : 0 < price Δ := one_pos.trans_le (price_one_le Δ)

theorem Control.bound (h : Control Δ a b) (i : Fin a.length) :
    (∑ j, b j * edge Δ (a.point i) (a.point j)) ≤ 1 + 4 * cost Δ :=
  (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two (cost_pos _).le)
    (mass_nonneg _ _))).trans (h.row i)

theorem Control.cross (h : Control Δ a b) (hd : 0 < Δ)
    (hs : ∀ j, radius (a.point j) ≤ 1/2) (i : Fin a.length) :
    (∑ j, b j * edge Δ (a.outer i) (a.point j)) ≤ cost Δ * 2 ∧
    (∑ j, b j * edge Δ (a.point i) (a.outer j)) ≤ cost Δ * 2 := by
  have hub (x : Fin a.length → ℝ) (hx : ∀ j, x j ≤ cost Δ * mass Δ (a.point j)) :
      (∑ j, b j * x j) ≤ cost Δ * 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h.total (cost_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_left_comm (cost Δ)]
    exact mul_le_mul_of_nonneg_left (hx j) (h.pos j).le
  constructor
  · refine hub _ fun j => (edge_cross hd (a.nonzero i) (hs i) (hs j)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
      (mass_nonneg _ _) (mass_le hd (a.inside i).le)) (cost_pos Δ).le
  · refine hub _ fun j => ?_
    rw [edge_comm]
    refine (edge_cross hd (a.nonzero j) (hs j) (hs i)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (mass_nonneg _ _) (mass_le hd (a.inside i).le)) (cost_pos Δ).le

theorem Control.doubled (h : Control Δ a b) (hd : 0 < Δ)
    (hs : ∀ j, radius (a.point j) ≤ 1/2) (i : Fin (a.length+a.length)) :
    (∑ j, Fin.append b b j * edge Δ (Fin.append a.outer a.point i)
      (Fin.append a.outer a.point j)) ≤ price Δ := by
  rw [Fin.sum_univ_add]
  cases i using Fin.addCases with
  | left i =>
    have he (j) : edge Δ (a.outer i) (a.outer j) = edge Δ (a.point i) (a.point j) :=
      edge_inv Δ (a.nonzero i) (a.nonzero j)
    simp only [Fin.append_left, Fin.append_right, he, price]
    linarith only [h.bound i, (h.cross hd hs i).1]
  | right i =>
    simp only [Fin.append_left, Fin.append_right, price]
    linarith only [h.bound i, (h.cross hd hs i).2]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Buffer
end
