module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Cell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose a coarsest physical mesh by a period power. All
refinements by any positive number of complete strides remain
on the same lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} {F F' : Frame κ} {u s K C ε : ℝ}
    {v : Space} {ρ a : Spacing} {M : Model F}

variable {β : ℕ}

theorem period (F : Frame κ) (l : ℝ) : ∃ j : ℕ, l ≤ F.period^j :=
  ((tendsto_pow_atTop_atTop_of_one_lt F.period_gt).eventually (eventually_ge_atTop l)).exists

theorem mesh (M : Model F) (hβ : F.period = β) (k : ℕ) :
    ∀ᶠ l : ℕ in atTop, Patch.Mesh M (F.period^k) (β^l) := by
  have hb : 1 < β := by
    have he := F.period_gt
    rw [hβ] at he
    exact_mod_cast he
  have ht : Tendsto (fun l : ℕ => 1/((β^l:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def,Pi.inv_def] using
      (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hb)).inv_tendsto_atTop
  have h₁ := ht.const_mul M.radius
  have h₂ := ((ht.const_mul 32).const_mul M.radius).const_mul M.guard
  have h₃ := ht.const_mul (F.period^k)
  simp only [mul_zero] at h₁ h₂ h₃
  filter_upwards [h₁.eventually_le_const zero_lt_one,
    h₂.eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    h₃.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with l he hi hj
  exact ⟨pow_pos (zero_lt_one.trans hb) _,Arm.outer hβ k l,he,hi,hj⟩

theorem refine_mesh {n b : ℕ} (d : Arm.Geometry M K) (e : Patch.Mesh M K n)
    {m : ℕ} (hb : (b:ℝ) = F.ratio.val^(m+1)) (hp : 0 < b) (j : ℕ) :
    Patch.Mesh M K (n*b^j) := by
  induction j with
  | zero => simpa using e
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    exact ih.down d hb hp

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
