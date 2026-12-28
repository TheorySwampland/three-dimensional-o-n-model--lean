module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm

/-! # Prediction of a centered difference after the short average -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh (Local)
open Stress.Fixed.Construction.Mesh.Grid (Law Input Controlled)
open Displacement
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {X Y : Observable} {l k : ℕ} {B : ℝ}

theorem predict_sub (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y) (k : ℕ) :
    prediction (X - Y) k ≤ prediction X k + prediction Y k := by
  have h := prediction_add_le hx (hy.smul (-1)) k
  rw [prediction_smul, abs_neg, abs_one, one_mul, neg_one_smul, ← sub_eq_add_neg] at h
  exact h

theorem border_bounded (hx : IsBoundedObservable X) (l : ℕ) (v : Site) :
    IsBoundedObservable (border l v X) :=
  IsBoundedObservable.finsetSum _ (fun u => hx.translate u) _

theorem border_price (hx : IsBoundedObservable X)
    (hB : 0 ≤ B) (ha : ∀ u ∈ box (l+1), prediction (move u X) k ≤ B)
    {v : Site} (hv : v ∈ box 1) :
    prediction (border l v X) k ≤ 6 * (2 * (l:ℝ) + 1)^2 * B := by
  refine (prediction_finsetSum_le k _ (fun u => hx.translate u) (edge l v)).trans ?_
  refine (Finset.sum_le_sum fun u hu => ha u (edge_subset hv l hu)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (edge_card hv l) hB

theorem central_price (hx : IsBoundedObservable X)
    (hB : 0 ≤ B) (ha : ∀ u ∈ box (l+1), prediction (move u X) k ≤ B) (i : Fin 3) :
    prediction (Displacement.central i (Displacement.average (box l) id X)) k ≤
      6 * B / (2 * (l:ℝ) + 1) := by
  rw [central_average, prediction_smul, abs_of_nonneg (by positivity)]
  have hu := (predict_sub (border_bounded hx l _) (border_bounded hx l _) k).trans
    (add_le_add (border_price hx hB ha (step_mem i)) (border_price hx hB ha (negative_mem i)))
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  rw [box_card]
  push_cast
  have hl : 0 < 2 * (l:ℝ) + 1 := by positivity
  field_simp
  ring

theorem Translates.entry_price {ν : Law} {U : Raw} {r : ℕ}
    (h : Translates ν U r B) (hk : r + (l+1) ≤ k) (i j a : Fin 3) :
    prediction (Displacement.central a (fun σ => smooth l U σ i j)) k ≤
      6 * B / (2 * (l:ℝ) + 1) := by
  have hz : (0 : Site) ∈ box 0 := mem_box_norm.mpr (by simp)
  have hx := (h 0 0 hz i j).bounded
  rw [QFTInfra.LatticeMaximalCorrelation.shift_zero] at hx
  apply central_price hx (h 0 0 hz i j).nonneg _ a
  intro u hu
  have ht := h (l+1) u hu i j
  exact (prediction_le_integral (by omega) ht.bounded.1 (ht.bounded.integrable _)).trans
    (free_le ht hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
