module

public import ONModel3D.StatisticalMechanics.Susceptibility.Bulk.Finite
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Cubic

/-! Pass the homogeneous window estimate to the lattice at fixed positive
field and fixed time scale. Cubic symmetry then bounds the radial moment
by three times its one-coordinate counterpart. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bulk

open Filter
open PhaseDiagram.Threshold (Side)
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (fieldKernel)

variable {N : ℕ+} {β B h s : ℝ} {i j k : Fin N} {n : ℕ}

theorem slice (hN : 2 ≤ N.val) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hβ : 0 < β)
    (hg : Response.Good N β B) (hh : 0 < h) (hh' : h ≤ 1) (hn : 2 ≤ n)
    (hs : (∑' x, fieldKernel β i j h x) = s) :
    h^2 * (∑' x, (rad x : ℝ)^2 * fieldKernel β i j h x) ≤
      216*B * ((n : ℝ)^2 * (h^2 * s) + (h*s)^2 * Scale.J n (fieldKernel β i j h) +
        Scale.tailSq n (fieldKernel β i j h)) := by
  have hm := Kernel.tendsto_sum hN hij hβ hh
  rw [hs] at hm
  have hu := (((hm.const_mul (h^2)).const_mul ((n : ℝ)^2)).add
    (((hm.const_mul h).pow 2).mul (Kernel.tendsto_J hN hij hβ hh n))).add
    (Kernel.tendsto_tailSq hN hij hβ hh n)
  have ha := (Kernel.tendsto_moment hN hij hβ hh 0).const_mul (h^2)
  have ht := le_of_tendsto_of_tendsto ha (hu.const_mul (72*B))
    ((Kernel.tendsto_side.eventually_ge_atTop (2*n)).mono fun L hL =>
      finite hij hik hjk hβ hg hh hh' hn hL)
  apply (mul_le_mul_of_nonneg_left (Kernel.moment_le hN hij hβ hh) (sq_nonneg h)).trans
  rw [mul_left_comm (h^2) 3]
  exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bulk
