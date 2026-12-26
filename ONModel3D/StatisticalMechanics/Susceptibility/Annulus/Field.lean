module

public import ONModel3D.StatisticalMechanics.Susceptibility.Annulus.Comparison
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Overlap

/-! Applying the weighted exterior comparison to the transverse kernel
at the prescribed field. For N = 3,4 the kernel itself supplies the mass.
For N ≥ 5 the geometric mean supplies it by the half-circle estimate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus

open PhaseDiagram
open PhaseDiagram.Decay.Radial (rad)
open Stiffness.Slab (fieldKernel)

variable {N : ℕ+} {β t s Q u : ℝ} {i j : Fin N} {p R : ℕ}

theorem field_comparison (hN : 3 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (ht : 0 < t)
    (hp : (p = 2 ∧ N.val ≤ 4) ∨ p = 3)
    (hu : 0 ≤ u) (hQ : 0 < Q) (hm : ∑' x, fieldKernel β i j t x = s)
    (hx : s = 8 * boxSum (isotropicState N β) R)
    (he : ∀ x ∉ box R, correlation (isotropicState N β) x ≤ u / rad x)
    (hb : (∑' x, (rad x : ℝ) ^ p * fieldKernel β i j t x) / Q ^ p ≤ s / 4) :
    s ≤ 5616 * u * Q ^ 2 := by
  have h₂ : 2 ≤ N.val := by omega
  have hG : ∀ x, 0 ≤ correlation (isotropicState N β) x := (Threshold.isotropic_bound h₂ hβ).nonneg
  have hT := Kernel.nonneg h₂ hij hβ ht
  have hs := Kernel.summable h₂ hij hβ ht
  have hs' : Summable fun x => (rad x : ℝ) ^ p * fieldKernel β i j t x := by
    refine (Kernel.weighted_limit h₂ hij hβ ht (w := fun x => (rad x : ℝ) ^ p)
      (C := 1) (d := p) ?_).1
    intro x
    rw [one_mul, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) _
  have hle (x : Site) : spinTwoPoint (isotropicState N β) x / N ≤
      correlation (isotropicState N β) x :=
    div_le_self (hG _) (Nat.one_le_cast.mpr N.pos)
  rcases hp with ⟨rfl, h₄⟩ | rfl
  · refine Annulus.compare hG hT hu hQ hs hm hx hs' hb hs hm.ge fun x => ?_
    exact direct_cost (hT x) (cover_nonneg hG hu hQ R x)
      ((Kernel.le_zero h₂ h₄ hij hβ ht x).trans (hle x)) (le_cover hG hu hQ he x)
  refine Annulus.compare hG hT hu hQ hs hm hx hs' hb (Kernel.overlap_limit h₂ hij hβ ht).1
    (hm.ge.trans (Kernel.overlap hN hij hβ ht)) fun x => ?_
  exact overlap_cost (hT x) (cover_nonneg hG hu hQ R x) (by positivity)
    ((hle x).trans (le_cover hG hu hQ he x))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Annulus
