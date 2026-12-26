module

public import ONModel3D.StatisticalMechanics.Susceptibility.Weak.Period

/-! Simultaneous passage of the four background estimates to arbitrarily
large trial tori. The added field is never taken to the lattice limit. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak

open Filter
open PhaseDiagram.Threshold (Side project)
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (fieldKernel torusKernel)
open Annulus (width)

variable {N : ℕ+} {i j k l : Fin N} {β h s A B D : ℝ} {n a : ℕ}

theorem frequently_small (axes : Torus.Axes i j k l) (hβ : 0 < β)
    (hh : 0 < h) (hh' : h ≤ 1) (hs : (∑' x, fieldKernel β i j h x) = s)
    (hp : Parameter.Bounds s n) (hn : 2 ≤ n) (ha : 4 * width s ≤ (a : ℝ)) (ha' : (a : ℝ) ≤ s)
    (hB : B < A) (hD : D < A)
    (hm : (∑' x, (rad x : ℝ) ^ 2 * fieldKernel β i j h x) ≤ B * s * width s ^ 2)
    (hJ : Scale.J n (fieldKernel β i j h) ≤ D * (s / Real.log s))
    (hQ : Scale.tailSq n (fieldKernel β i j h) ≤ D * (s ^ 2 / (n : ℝ) ^ 3)) :
    ∃ᶠ L : Side in atTop, ∃ P : Trial N β s n a L,
      P.K = torusKernel i j β h (project L) ∧ Small P A := by
  have hs₀ := zero_lt_one.trans_le hp.one_le
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha₀ : 0 < a := by
    exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 4) hp.width_pos).trans_le ha
  have hN : 2 ≤ N.val := (by decide : 2 ≤ 5).trans axes.size
  have h₁ := (Kernel.tendsto_sum hN axes.ij hβ hh).eventually_lt_const
    (hs.trans_lt (show s < 2 * s by linarith only [hs₀]))
  have h₂ := (Kernel.tendsto_radius hN axes.ij hβ hh).eventually_lt_const (hm.trans_lt
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hB hs₀) (sq_pos_of_pos hp.width_pos)))
  have h₃ := (Kernel.tendsto_J hN axes.ij hβ hh n).eventually_lt_const (hJ.trans_lt
    (mul_lt_mul_of_pos_right hD (div_pos hs₀ hp.log_pos)))
  have h₄ := (Kernel.tendsto_tailSq hN axes.ij hβ hh n).eventually_lt_const (hQ.trans_lt
    (mul_lt_mul_of_pos_right hD (by positivity)))
  refine (frequently_period ha₀ n).mp ?_
  filter_upwards [h₁, h₂, h₃, h₄] with L h₁' h₂' h₃' h₄' hL
  let P : Trial N β s n a L :=
    ⟨i, j, k, l, h, axes, hβ, ⟨hh, hh'⟩, hp, hn, ha, ha', hL.1, hL.2⟩
  exact ⟨P, rfl, h₁'.le, h₂'.le, h₃'.le, h₄'.le⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Weak
