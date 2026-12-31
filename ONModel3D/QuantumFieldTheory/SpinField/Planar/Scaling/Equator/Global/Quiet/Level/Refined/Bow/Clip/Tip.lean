module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Later
import Mathlib.Tactic.Linarith

/-! The centre of a local cutting window follows a Lipschitz
path after applying the physical dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Set Metric Real
open Latitude (widths)
open Bow.Fan (Chart Steady reach zoom zoom_change)
open Terminal (view)
open scoped Pointwise

def tip (θ : ℝ) (p : ℝ → ℂ) (r : ℝ) := Level.orbit (θ,r) • p r

variable {C θ β w l r s : ℝ} {g : Chart} {X Y S U V : ℝ → Set ℂ}
    {p : ℝ → ℂ}

def End (g : Chart) (p : ℝ → ℂ) := p = g.start ∨ p = g.finish

namespace Setup

theorem tip_bound (e : Setup C θ β w l g X Y) (hp : End g p) (hr : r ∈ widths) :
    ‖tip θ p r‖ ≤ 2 := by
  have h : ‖p r‖ ≤ 2/3 := hp.elim (fun he => he.symm ▸ (e.ends hr).1)
    (fun he => he.symm ▸ (e.ends hr).2)
  rw [tip,norm_smul,Real.norm_of_nonneg (orbit_pos (z := (θ,r)) ⟨e.base,hr⟩).le]
  linarith only [mul_le_mul (zoom e.base hr).2 h (norm_nonneg _) (by norm_num)]

theorem tip_motion (e : Setup C θ β w l g X Y) (hp : End g p)
    (hr : r ∈ widths) (hs : s ∈ widths) (he : r < s) :
    dist (tip θ p r) (tip θ p s) ≤ C*|r-s| := by
  have hm : Steady 50000 p :=
    hp.elim (fun he => he.symm ▸ e.sweep.start) (fun he => he.symm ▸ e.sweep.finish)
  have hh : ‖p r‖ ≤ 2/3 := hp.elim (fun he => he.symm ▸ (e.ends hr).1)
    (fun he => he.symm ▸ (e.ends hr).2)
  have hv := zoom_change e.base hr hs he
  have hz := zoom e.base hs
  unfold tip
  refine (dist_triangle _ (Level.orbit (θ,s) • p r) _).trans ?_
  rw [dist_eq_norm _ (Level.orbit (θ,s) • p r),← sub_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonpos (by linarith only [hv.1,he]),neg_sub,dist_smul₀,
    Real.norm_of_nonneg (by linarith only [hz.1])]
  have hu := mul_le_mul hv.2 hh (norm_nonneg _) (by linarith only [he])
  have hi := mul_le_mul hz.2 (hm r hr s hs) dist_nonneg (by norm_num)
  rw [abs_of_neg (sub_neg.mpr he),neg_sub] at hi ⊢
  linarith only [hu,hi,mul_le_mul_of_nonneg_right e.cost (sub_nonneg.mpr he.le),he]

theorem tip_steady (e : Setup C θ β w l g X Y) (hp : End g p) :
    Steady C (tip θ p) := by
  intro r hr s hs
  rcases lt_trichotomy r s with he|he|he
  · exact e.tip_motion hp hr hs he
  · simp [he]
  rw [dist_comm,abs_sub_comm]
  exact e.tip_motion hp hs hr he

theorem tip_close (e : Setup C θ β w l g X Y) (hr : r ∈ widths) {x : ℂ}
    (hx : dist x (p r) ≤ 3*w) :
    dist (Level.orbit (θ,r) • x) (tip θ p r) ≤ 9*w := by
  rw [tip,dist_smul₀,Real.norm_of_nonneg (orbit_pos (z := (θ,r)) ⟨e.base,hr⟩).le]
  linarith only [mul_le_mul (zoom e.base hr).2 hx dist_nonneg (by norm_num)]

end Setup

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
