module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Bound
import Mathlib.Tactic.Positivity

/-! Odd widths along the powers of three. A sufficiently fine
subdivision remains admissible after every further refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open Filter MeasureTheory
open Recovery.Layer.Band.Tree (combine width_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

def tri : ℕ → ℕ
  | 0 => 0
  | i+1 => combine 1 (tri i)

theorem width_tri (i : ℕ) : width (tri i) = 3^i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tri,width_combine,ih,pow_succ]; rfl

theorem tri_add (i j : ℕ) : tri (i+j) = combine (tri i) (tri j) := by
  have h := width_tri (i+j)
  rw [pow_add,← width_tri,← width_tri,Nat.mul_comm,← width_combine] at h
  unfold width at h
  omega

theorem le_tri (i : ℕ) : i ≤ tri i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [tri,combine,width]; omega

theorem tri_top : Tendsto tri atTop atTop :=
  tendsto_atTop_mono le_tri tendsto_id

namespace Sheet

open Stress.Fixed.Construction

variable {ν : Mesh.Grid.Law} {ε m : ℝ} {G q n r : ℕ} {R : Range ν ε G q m}

theorem Range.Fine.mono (h : R.Fine n) (hr : n ≤ r) : R.Fine r := by
  have hp : 0 < ((q*n:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos R.height h.positive)
  have he : ((q*r:ℕ):ℝ)⁻¹ ≤ ((q*n:ℕ):ℝ)⁻¹ :=
    by simpa only [one_div] using
      one_div_le_one_div_of_le hp (Nat.cast_le.mpr (Nat.mul_le_mul_left q hr))
  exact ⟨h.positive.trans_le hr,he.trans h.wide,he.trans h.narrow⟩

theorem Range.eventual (R : Range ν ε G q m) : ∀ᶠ b : ℕ in atTop, R.Fine (3^b) := by
  have hu : Tendsto (fun b : ℕ => (3:ℕ)^b) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hv : Tendsto (fun b : ℕ => q * 3^b) atTop atTop :=
    tendsto_atTop_mono (fun b => Nat.le_mul_of_pos_left _ R.height) hu
  have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hv).inv_tendsto_atTop
  filter_upwards [h.eventually_le_const R.broad,h.eventually_le_const R.thin] with b h₁ h₂
  exact ⟨by positivity,h₁,h₂⟩

end Sheet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
