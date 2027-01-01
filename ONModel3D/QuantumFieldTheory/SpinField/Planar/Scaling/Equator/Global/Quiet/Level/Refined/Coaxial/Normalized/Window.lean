module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Tight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Location
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Read the positive stereographic weight in the common chord chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
namespace Normalized

open Metric Real Set Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact Rigid value residual Factor)
open scoped RealInnerProductSpace

variable {E θ a ε δ η r s b b₁ b₂ U u c h C β : ℝ} {x : Space}
    {g : Chart} {P : ℝ → ℂ} {Q : ℝ → Rigid} {t v m n k l : ℝ → ℝ}

def window (θ : ℝ) (Q : ℝ → Rigid) (x : Space) (r : ℝ) :=
  (1/4:ℝ) * (orbit (θ,r) * orbit (θ,r)) * (1 + ((Q r).symm x) 0)

theorem window_eq (θ : ℝ) (Q : ℝ → Rigid) (r : ℝ) (z : ℂ) :
    window θ Q (physical θ Q r z) r = 2*orbit (θ,r)^2/(4+‖orbit (θ,r) • z‖^2) := by
  rw [window,physical,LinearIsometryEquiv.symm_apply_apply,Stack.Portal.lift,stereo_zero]
  field_simp
  ring

theorem orbit_tight (ht : θ ∈ belt) : Tight 3 (fun r => orbit (θ,r)) := by
  constructor
  · intro r hr
    rw [abs_of_pos (orbit_pos (z := (θ,r)) ⟨ht,hr⟩)]
    exact (Pencil.orbit_range ht hr).2.trans (by norm_num)
  intro r hr s hs
  rw [Real.dist_eq]
  rcases lt_trichotomy r s with he | he | he
  · rw [abs_sub_comm,abs_sub_comm r,abs_of_pos (sub_pos.mpr he)]
    linarith only [Pencil.orbit_change ht hr hs he,he]
  · simp [he]
  rw [abs_of_pos (sub_pos.mpr he)]
  linarith only [Pencil.orbit_change ht hs hr he,he]

theorem window_tight (hE : 1 ≤ E) (ht : θ ∈ belt)
    (hv : View E θ a ε g b₁ b₂ P Q t v m n) (hx : ‖x‖ = 1) :
    Tight (9*(1+E)) (window θ Q x) := by
  have hq : Tight E (fun r => ((Q r).symm x) 0) := by
    constructor
    · intro r _
      exact (component _ _).trans (((Q r).symm.norm_map x).trans_le (hx.trans_le hE))
    intro r hr s hs
    rw [Real.dist_eq]
    refine (show |((Q r).symm x) 0 - ((Q s).symm x) 0| ≤
      ‖(Q r).symm x - (Q s).symm x‖ from component ((Q r).symm x - (Q s).symm x) 0).trans ?_
    rw [← (Q r).norm_map,map_sub,LinearIsometryEquiv.apply_symm_apply]
    have he := hv.motion s hs r hr ((Q s).symm x)
    rwa [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.norm_map,hx,mul_one,
      abs_sub_comm] at he
  have ho := orbit_tight ht
  exact enlarge (times (scale (times ho ho) (1/4)) (plus (fixed (abs_one.le : |(1:ℝ)| ≤ 1)) hq))
    (by norm_num)

end Normalized
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
