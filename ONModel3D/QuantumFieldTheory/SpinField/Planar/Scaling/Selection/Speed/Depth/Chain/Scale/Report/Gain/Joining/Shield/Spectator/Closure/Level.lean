module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Absolute
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith

/-! Recover every strict upper level of a bounded multiplier by powers of a positive contraction, with no boundary regularity assumption on the field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure

open Filter MeasureTheory Network
open scoped Classical Topology

variable {Ω : Type}

namespace Tests

variable (P : Tests Ω)

theorem positive_event {f : Ω → ℝ} (hf : f ∈ P.action) (hb : ∀ x, |f x| ≤ 1) :
    P.Admits {x | 0 < f x} := by
  let z : Ω → ℝ := fun x => (f x + |f x|)/2
  have hz : z ∈ P.action := by
    convert P.action.smul_mem (P.action.add_mem hf (P.absolute hf hb)) (2:ℝ)⁻¹ using 1
    funext x
    simp only [z,Pi.smul_apply,Pi.add_apply,smul_eq_mul,div_eq_inv_mul]
  have hl (x) : 0 ≤ z x := by unfold z; linarith only [neg_le_abs (f x)]
  have hr (x) : z x ≤ 1 := by unfold z; linarith only [le_abs_self (f x),hb x]
  refine P.action_stable (fun n => 1 - (1 - z) ^ n) _ 1
    (fun n => P.action.sub_mem P.action.one_mem (P.action.pow_mem
      (P.action.sub_mem P.action.one_mem hz) n)) ?_ ?_
  · intro n x
    change |1 - (1 - z x)^n| ≤ 1
    have hb₁ := pow_nonneg (sub_nonneg.mpr (hr x)) n
    have hb₂ := pow_le_one₀ (sub_nonneg.mpr (hr x)) (sub_le_self 1 (hl x)) (n := n)
    rw [abs_of_nonneg (sub_nonneg.mpr hb₂)]
    exact sub_le_self 1 hb₁
  intro x
  change Tendsto (fun n : ℕ => 1 - (1 - z x)^n) atTop _
  by_cases hx : 0 < f x
  · rw [Set.indicator_of_mem (show x ∈ {x | 0 < f x} from hx)]
    have hp : 0 < z x := by unfold z; linarith only [hx,abs_nonneg (f x)]
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (hr x)) (sub_lt_self 1 hp))
  rw [Set.indicator_of_notMem (show x ∉ {x | 0 < f x} from hx)]
  have hz₀ : z x = 0 := by simp [z,abs_of_nonpos (not_lt.mp hx)]
  simp only [hz₀,sub_zero,one_pow,sub_self]
  exact tendsto_const_nhds

theorem measures {f : Ω → ℝ} (hf : f ∈ P.action) (hb : ∀ x, |f x| ≤ 1) :
    Measurable[P.events] f := by
  let _ := P.events
  apply measurable_of_Ioi
  intro c
  have hc : 0 < 1 + |c| := add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)
  let g := fun x => (f x-c)/(1+|c|)
  have hg : g ∈ P.action := by
    convert P.action.smul_mem (P.action.sub_mem hf (P.const c)) (1 + |c|)⁻¹ using 1
    funext x
    simp only [g,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_inv_mul]
  have ht (x) : |g x| ≤ 1 := by
    unfold g
    rw [abs_div,abs_of_pos hc,div_le_one hc]
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add (hb x) (abs_neg _).le)
  have he : f ⁻¹' Set.Ioi c = {x | 0 < g x} := by
    ext x
    change c < f x ↔ 0 < (f x-c)/(1+|c|)
    exact ((lt_div_iff₀ hc).trans (by rw [zero_mul,sub_pos])).symm
  rw [he]
  exact P.positive_event hg ht

end Tests

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure
end
