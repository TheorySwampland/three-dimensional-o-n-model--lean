module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Rate

/-! The common wall can be read at the exact logarithm of its
integer radius. This lies in the time interval controlled by the
measured tensor estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes

open Critical Filter Stress.Fixed
open Equator.Peak.Wall (terminal)
open Speed (error spacing)

variable {ξ σ : ℝ} {U : ℝ → Raw}

theorem log_radius (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    ∀ᶠ t in atTop,
      |Real.log (predictionRadius ξ σ t) - t| ≤ (Real.log 256 + 2*σ)*t^ξ := by
  filter_upwards [radius_bounds hξ hξ₁ hσ,terminal_log,eventually_ge_atTop 1] with t hr ht hu
  let L := predictionRadius ξ σ t
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le hr.1)
  have h₀ := Real.log_le_log hL (Nat.cast_le (α := ℝ) |>.mpr hr.2.1)
  rw [abs_of_nonpos (sub_nonpos.mpr (h₀.trans ht.2))]
  have hn : Real.exp t ≤ 2 * terminal t := by
    have hv := Nat.div_two_lt_floor (Real.one_le_exp_iff.mpr (zero_le_one.trans hu))
    change Real.exp t / 2 < terminal t at hv
    linarith
  have hy : Real.exp t / L ≤ 256 * error ξ t ^ (-(2*σ)) := by
    refine (div_le_div_of_nonneg_right hn hL.le).trans ?_
    rw [mul_div_assoc]
    linarith only [hr.2.2]
  have he := Speed.error_pos ξ t
  have hy' := Real.log_le_log (by positivity) hy
  rw [Real.log_div (by positivity) hL.ne', Real.log_exp,Real.log_mul (by norm_num)
    (by positivity), Real.log_rpow he,error,Real.log_exp] at hy'
  have hz := le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 256))
    (Real.one_le_rpow hu hξ.le)
  linarith only [hz,hy']

private theorem tensor_entry (V : Raw) {L : ℕ} (hL : 0 < L) (i j : Fin 3) :
    (L:ℝ)^3 * prediction (fun ω => V ω i j) L ≤ Ward.price₃ V (Real.log L) := by
  let s := Real.log (L:ℝ)
  let f (i j) := prediction (tensor (spacing s) V i j) (terminal s)
  have hf (i j) : 0 ≤ f i j := prediction_nonneg _ _
  refine le_trans (b := f i j) ?_ ((Finset.single_le_sum (f := f i)
    (fun k _ => hf i k) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, f i j)
      (fun k _ => Finset.sum_nonneg fun l _ => hf k l) (Finset.mem_univ i)))
  have hn : 0 < (L:ℝ) := by exact_mod_cast hL
  simp only [f, tensor, s, spacing, terminal, Real.exp_log hn, Real.exp_neg, inv_inv,
    Nat.floor_natCast, prediction_smul, abs_of_pos (pow_pos hn 3), le_refl]

theorem measured_price (hU : TensorWindow U ξ) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in atTop,
      let L := predictionRadius ξ σ t
      ∀ i j : Fin 3, (L:ℝ)^3 * prediction (fun ω => U t ω i j) L ≤ D := by
  have hh : 0 < Real.log 256 + 2*σ :=
    add_pos (Real.log_pos (by norm_num)) (by positivity)
  obtain ⟨D,hD⟩ := hU _ hh
  refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left ..),?_⟩
  filter_upwards [hD,log_radius hξ hξ₁ hσ,radius_bounds hξ hξ₁ hσ] with t ht h hr
  intro L i j
  exact (tensor_entry (U t) ((by decide : 0 < 2).trans_le hr.1) i j).trans
    ((ht _ h).trans (le_max_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common.Stokes
