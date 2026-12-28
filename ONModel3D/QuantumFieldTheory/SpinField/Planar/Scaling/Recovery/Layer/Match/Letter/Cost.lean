module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Box
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sampling error after the coarse normalization. The quadratic
upper power of the axial ratio leaves one inverse side length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw

open MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open NonGaussian.Threshold (axial)

variable {ν : State} {α C T W z ε : ℝ} {l m : ℕ} {w : Site → ℝ}

theorem cost (g : Growth ν α C) (hl : 1 ≤ l) (hT : 0 ≤ T)
    (hz : z^2 ≤ T * (axial ν l / axial ν (width m*l)))
    (hw : ∀ i ∈ box m, |w i| ≤ W/(width m:ℝ)^3) :
    8 * (∑ d : ↥(box m), (w d.val * z)^2) ≤ 8 * W^2 * T * C^2 / (width m:ℝ) := by
  have hb : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  have hs : z^2 ≤ T*C^2*(width m:ℝ)^2 := hz.trans (scale_bound g hT hl (width_pos m))
  have h (d : ↥(box m)) (_ : d ∈ Finset.univ) :
      (w d.val * z)^2 ≤ (W/(width m:ℝ)^3)^2 * (T*C^2*(width m:ℝ)^2) := by
    rw [mul_pow,← sq_abs (w _)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hw _ d.property) _) hs
      (sq_nonneg _) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,box_card]
  rw [show 2*m+1 = width m from rfl,Nat.cast_pow]
  field_simp

theorem eventually_cost (g : Growth ν α C) (W : ℝ) (hT : 0 ≤ T) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ {l : ℕ} {z : ℝ} {w : Site → ℝ}, 1 ≤ l →
    z^2 ≤ T * (axial ν l / axial ν (width m*l)) →
    (∀ i ∈ box m, |w i| ≤ W/(width m:ℝ)^3) →
    8 * (∑ d : ↥(box m), (w d.val * z)^2) ≤ ε := by
  have ht : Tendsto width atTop atTop :=
    tendsto_atTop_mono (fun m => show id m ≤ width m by unfold id width; omega) tendsto_id
  filter_upwards [(tendsto_natCast_atTop_atTop.comp ht).eventually_ge_atTop
    (8 * W^2 * T * C^2 / ε)] with m h l z w hl hz hw
  refine (cost g hl hT hz hw).trans ?_
  rw [div_le_iff₀ (Nat.cast_pos.mpr (width_pos m)),mul_comm ε]
  exact (div_le_iff₀ he).mp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Draw
end
