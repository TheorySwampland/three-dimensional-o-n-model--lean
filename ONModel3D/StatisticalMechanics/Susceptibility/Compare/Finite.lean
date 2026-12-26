module

public import ONModel3D.StatisticalMechanics.Susceptibility.Compare.Plain
public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Mono

/-! Compare the two finite XY systems on the same torus at a common
positive field, before passing either system to infinite volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Compare

open PhaseDiagram.Threshold (Cube Side project)
open Stiffness.Slab (torusKernel kernel_shift)
open Response (volume axisMoment)
open Profile (plain)
open Window (level radius)

variable {β γ h : ℝ}

def matrix (L : Side) (β h : ℝ) : Cube L → Cube L → ℝ :=
  Ray.T Prod.fst (FixedCenter.Large.target (project L)) (fun _ => β) (fun _ => h)

theorem shift (L : Side) (β h : ℝ) (x y : Cube L) :
    matrix L β h x y = torusKernel (N := 2) 0 1 β h (project L) (y - x) :=
  kernel_shift (project L) x y

theorem mono (hβ : 0 ≤ β) (hle : β ≤ γ) (hh : 0 < h) (L : Side) :
    Response.form 1 plain (matrix L β h) ≤ Response.form 1 plain (matrix L γ h) := by
  have hm := Ray.mono Prod.fst (FixedCenter.Large.target (project L))
    (fun _ => hβ) (fun _ => hle) (fun _ => hh.le) (fun _ => le_rfl) (fun x => plain (x 0))
  change Response.form (fun _ => h) plain (matrix L β h) ≤
    Response.form (fun _ => h) plain (matrix L γ h) at hm
  have he : (fun _ : ZMod L.val => h) = h • (1 : ZMod L.val → ℝ) := by ext; simp
  rw [he, Response.form_smul, Response.form_smul] at hm
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hh)).mp hm

theorem finite (hβ : 0 ≤ β) (hle : β ≤ γ) (hh : 0 < h) (L : Side) :
    (∑ z : Cube L, (level (z 0) : ℝ) ^ 2 * torusKernel (N := 2) 0 1 β h (project L) z) ≤
      72 * ∑ z : Cube L, (radius z : ℝ) ^ 2 * torusKernel (N := 2) 0 1 γ h (project L) z := by
  have hl := Response.plain_lower (shift L β h) (fun z => Kernel.torus_nonneg Ray.axes hβ z)
  have hu := plain_upper (shift L γ h) (fun z => Kernel.torus_nonneg Ray.axes (hβ.trans hle) z)
  apply (mul_le_mul_iff_right₀ (Response.volume_pos L)).mp
  rw [mul_left_comm (volume L) 72]
  exact hl.trans (mul_le_mul_of_nonneg_left ((mono hβ hle hh L).trans hu) (by norm_num))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Compare
end
