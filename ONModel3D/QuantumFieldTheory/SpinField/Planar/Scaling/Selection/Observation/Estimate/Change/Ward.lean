module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Timing

/-! # The time comparison in the units of the magnetic Ward estimates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Speed (spacing error)
open scoped Topology
open Stress.Fixed.Construction.Mesh.Grid

variable {ν : Law} {V : ℝ → Raw} {A C γ c H p α κ ξ t₀ s : ℝ} {k : ℕ}

private theorem wall_factor (hs : 0 ≤ s) : Real.exp s ≤ 2 * terminal s := by
  have he : Real.exp s / 2 < terminal s := Nat.div_two_lt_floor (Real.one_le_exp_iff.mpr hs)
  linarith

theorem divergence_price (V : Raw) (hs : 0 ≤ s) :
    price V s ≤ 16 * total V (terminal s) := by
  rw [price_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bill_le_total V (terminal s)) (by norm_num))
  rw [bill,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => prediction_nonneg ..)
  exact (pow_le_pow_left₀ (Real.exp_pos _).le (wall_factor hs) 4).trans_eq (by ring)

theorem tensor_price (V : Raw) (hs : 0 ≤ s) :
    Ward.price₃ V s ≤ 8 * total V (terminal s) := by
  have he : Ward.price₃ V s =
      Real.exp s ^ 3 * ∑ i, ∑ j, prediction (fun σ => V σ i j) (terminal s) := by
    simp only [Ward.price₃,tensor,spacing,Real.exp_neg,inv_inv,prediction_smul,
      abs_of_nonneg (pow_pos (Real.exp_pos s) 3).le,Finset.mul_sum]
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bulk_le_total V (terminal s)) (by norm_num))
  rw [bulk,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => prediction_nonneg ..)
  exact (pow_le_pow_left₀ (Real.exp_pos _).le (wall_factor hs) 3).trans_eq (by ring)

theorem Interval.change (h : Interval V α κ ξ) (hξ : 0 < ξ) (hξ' : ξ < 1) (t₀ : ℝ) :
    Ward.ChangeBound V t₀ α κ ξ := by
  intro σ hσ L
  obtain ⟨C,hC,hp⟩ := Cover.eventually_period hξ hξ' hσ L
  obtain ⟨ε,hε,he⟩ := h C hC
  refine ⟨ε,0,hε,le_rfl,?_⟩
  filter_upwards [hp,he, late hξ' C,eventually_ge_atTop (0:ℝ)] with t hu ht hl ht₀
  intro j hj s _ hs
  have hs' := hs.trans (hu j hj)
  have hs₀ : 0 ≤ s := by linarith only [(abs_le.mp hs').1,hl,ht₀]
  rw [changeError,neg_zero,Real.rpow_zero,mul_one]
  exact (divergence_price _ hs₀).trans (ht s hs')

theorem Uniform.interval (hν : IsFreeBoundaryState betaChi ν) {W : Grid.Window} {Y : Marks}
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hη : ξ < 1/200 * (α/20) * κ)
    (h : Uniform ν (Net.reading W ν Y k) A C γ c H p)
    (hr : RootBound ν (Net.reading W ν Y k) (reportScale α κ) A C γ c H p) :
    Interval (fun t => reading (Net.reading W ν Y k) (reportScale α κ) A (terminal t)) α κ ξ := by
  refine (h.steps hp hr).interval hp hξ hξ' hη ?_
  filter_upwards [hp.length.eventually_ge_atTop 4] with n hℓ
  exact reading_data hν W Y hk hℓ (depth_one hA (reportScale_pos ..) (reportScale_le_one ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
