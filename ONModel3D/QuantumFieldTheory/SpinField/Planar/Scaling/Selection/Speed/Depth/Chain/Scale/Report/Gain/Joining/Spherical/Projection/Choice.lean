module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Subdivision.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Select the same near-center offset set on every face
and at every depth. The child embedding is globally injective. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Atlas

structure Choice (b : ℕ) (c κ : ℝ) where
  S : Finset (Cell.Digit b)
  nonempty : S.Nonempty
  count : κ*b^3 ≤ (S.card:ℝ)
  near : ∀ (n : ℕ) (y : Cell n), ∀ i ∈ S,
    dist (y.child i).center y.center ≤ c/n

variable {c κ τ a : ℝ} {n b : ℕ}

theorem choose (hc : 0 < c) :
    ∃ κ > (0:ℝ), ∀ᶠ b in atTop, Nonempty (Choice b c κ) := by
  obtain ⟨k,hk,h⟩ := Cell.near hc
  exact ⟨k,hk,h.mono fun _ ⟨s,hs,hc',he⟩ => ⟨s,hs,hc',he⟩⟩

namespace Choice

variable (p : Choice b c κ)

def pick (n : ℕ) : Cell n × ↥p.S ↪ Cell (n*b) where
  toFun x := x.1.child x.2.val
  inj' := by
    rintro ⟨u,i⟩ ⟨v,j⟩ h
    have he : (u,i.val) = (v,j.val) := (Cell.child_injective n b) h
    exact Prod.ext (congrArg (fun a : Cell n × Cell.Digit b => a.1) he) (Subtype.ext (congrArg (fun a : Cell n × Cell.Digit b => a.2) he))

theorem close (u : Cell n) (i : ↥p.S) :
    dist (p.pick n (u,i)).center u.center ≤ c/n := p.near n u i i.property

theorem weight (ha : 0 < a) (hτ : 0 ≤ τ) (ht : τ ≤ log 2) (hc : c/n ≤ a)
    (z : Space) (u : Cell n) (i : ↥p.S) :
    exp (τ * dist (p.pick n (u,i)).center z / a - τ * dist u.center z / a) ≤ 2 := by
  rw [← sub_div,← mul_sub]
  apply (exp_le_exp.mpr _).trans (exp_log (by norm_num : (0:ℝ) < 2)).le
  refine le_trans ?_ ht
  rw [div_le_iff₀ ha]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_iff_le_add.mpr (dist_triangle _ _ _)).trans ((p.close u i).trans hc)) hτ

end Choice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
