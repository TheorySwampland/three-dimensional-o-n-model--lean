module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Action
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

/-! Approximate the absolute value on the unit interval from below by bounded polynomials. This recovers continuous cutoffs in the multiplier algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure

open Filter MeasureTheory Network
open scoped Classical Topology

variable {Ω : Type}

def root (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => root x n + (x^2 - root x n ^ 2) / 2

theorem root_bounds {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    0 ≤ root x n ∧ root x n ≤ |x| := by
  induction n with
  | zero => exact ⟨le_rfl,abs_nonneg _⟩
  | succ n ih =>
    rw [root,← sq_abs x]
    have h := mul_nonneg (sub_nonneg.mpr ih.2) (show 0 ≤ 2 - |x| - root x n by linarith)
    constructor
    · linarith only [ih.1,pow_le_pow_left₀ ih.1 ih.2 2]
    nlinarith only [h]

theorem root_limit {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto (root x) atTop (𝓝 |x|) := by
  let a := ⨆ n, root x n
  have h : Tendsto (root x) atTop (𝓝 a) := by
    refine tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => ?_)
      ⟨|x|,by rintro _ ⟨n,rfl⟩; exact (root_bounds hx n).2⟩
    obtain ⟨hn,hm⟩ := root_bounds hx n
    rw [root]
    linarith only [pow_le_pow_left₀ hn hm 2,sq_abs x]
  have he : a = a + (x^2 - a^2) / 2 :=
    tendsto_nhds_unique (h.comp (tendsto_add_atTop_nat 1))
      (h.add ((tendsto_const_nhds.sub (h.pow 2)).div_const _))
  have hp : 0 ≤ a := ge_of_tendsto h (.of_forall fun n => (root_bounds hx n).1)
  have hh : a = |x| := le_antisymm
    (le_of_tendsto h (.of_forall fun n => (root_bounds hx n).2))
    (by by_contra! hn; nlinarith only [he,pow_lt_pow_left₀ hn hp (by decide : 2 ≠ 0),sq_abs x])
  exact hh ▸ h

theorem Tests.absolute (P : Tests Ω) {f : Ω → ℝ} (hf : f ∈ P.action)
    (hb : ∀ x, |f x| ≤ 1) : (fun x => |f x|) ∈ P.action := by
  refine P.action_stable (fun n x => root (f x) n) _ 1 ?_
    (fun n x => (abs_of_nonneg (root_bounds (hb x) n).1).trans_le
      ((root_bounds (hb x) n).2.trans (hb x))) (fun x => root_limit (hb x))
  intro n
  induction n with
  | zero => exact P.action.zero_mem
  | succ n ih =>
    have hh := P.action.add_mem ih (P.action.smul_mem
      (P.action.sub_mem (P.action.pow_mem hf 2) (P.action.pow_mem ih 2)) ((2:ℝ)⁻¹))
    change (fun x => root (f x) (n+1)) ∈ P.action
    convert hh using 1
    funext x
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.pow_apply,smul_eq_mul,root,
      div_eq_inv_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure
end
