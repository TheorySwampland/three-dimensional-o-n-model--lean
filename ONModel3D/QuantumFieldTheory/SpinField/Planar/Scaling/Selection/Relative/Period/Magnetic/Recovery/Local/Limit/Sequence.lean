module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Limit.Motion
import Mathlib.Tactic.Abel

/-! The limiting response of the compressed inhomogeneous
recurrence is independent of the elementary seed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit

open Filter
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E →L[ℝ] E} {T : ℕ → E →L[ℝ] E} {x e : ℕ → E} {b d : E}


def sequence (T : ℕ → E →L[ℝ] E) (e : ℕ → E) (d : E) : ℕ → E
  | 0 => d
  | j+1 => T j (sequence T e d j) + e j

theorem sequence_zero : sequence T e d 0 = d := rfl

theorem sequence_step (j : ℕ) :
    sequence T e d (j+1) = T j (sequence T e d j) + e j := rfl

theorem converge (hG : Summable fun j : ℕ => ‖G^j‖)
    (hT : Tendsto T atTop (𝓝 G)) (he : Tendsto e atTop (𝓝 b))
    (hx : ∀ n, x (n+1) = T n (x n) + e n) (hd : d = G d + b) :
    Tendsto x atTop (𝓝 d) := by
  have hh : Tendsto (fun n => T n d + e n - d) atTop (𝓝 0) := by
    have htd : Tendsto (fun n => T n d) atTop (𝓝 (G d)) :=
      ((ContinuousLinearMap.apply ℝ E d).continuous.tendsto G).comp hT
    have ht := (htd.add he).sub_const d
    rwa [← hd,sub_self] at ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_zero_iff_norm_tendsto_zero.mp (stable (x := fun n => x n-d) hG hT hh ?_))
  intro n
  rw [hx,map_sub]
  abel

variable [CompleteSpace E]

def fixed (G : E →L[ℝ] E) (b : E) := (∑' n : ℕ, G^n) b

theorem fixed_eq (hG : Summable fun j : ℕ => ‖G^j‖) :
    fixed G b = G (fixed G b) + b := by
  have ht := congrArg (fun f : E →L[ℝ] E => f b) hG.of_norm.one_sub_mul_tsum_pow
  change (1-G) (fixed G b) = b at ht
  rw [_root_.sub_apply,one_apply_eq_self] at ht
  exact sub_eq_iff_eq_add'.mp ht

theorem sequence_limit (hG : Summable fun j : ℕ => ‖G^j‖)
    (hT : Tendsto T atTop (𝓝 G)) (he : Tendsto e atTop (𝓝 b)) (d : E) :
    Tendsto (sequence T e d) atTop (𝓝 (fixed G b)) :=
  converge hG hT he sequence_step (fixed_eq hG)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Limit
end
