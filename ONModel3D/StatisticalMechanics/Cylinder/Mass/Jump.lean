module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Weight
import Mathlib.Tactic

/-! The moment costs five powers of the width. Using seventh powers
in the local estimates leaves a summable difference with room to
absorb the fixed aspect ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open MeasureTheory Filter High
open Stiffness.Slab (torusKernel)
open LeeYang (mean prior)
open scoped Topology

variable {N L a b d B : ℕ+} {β ρ m h h₀ δ : ℝ} {j : Fin N}

open Displacement (separation)

private theorem absorb (M : ℕ) (hL : 320 * (M:ℝ)^3 ≤ L.val) :
    charge L M * (1/(L.val:ℝ)^7) + (charge L M * (3/(L.val:ℝ)^7) +
      charge L M * (1/(L.val:ℝ)^7)) ≤ 1/(L.val:ℝ) - 1/((2*L : ℕ+).val:ℝ) := by
  have hp := Shape.width_pos L
  rw [charge, Excess.twice_val]
  field_simp
  linarith only [hL]

theorem moment_jump (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (hj : j ≠ 0) (M : ℕ) [NeZero M]
    (hs : Separated N β (bound M) h₀) (hδ : 0 < δ) (hd : δ < 1) :
    ∀ᶠ L in Shape.widths, ∀ h : ℝ, (L.val:ℝ)^(-2+δ) ≤ h → h ≤ h₀ → h ≤ 1 →
      ∀ i, |moment (2*L) M j β h i - moment L M j β h i| ≤
        1/(L.val:ℝ) - 1/((2*L : ℕ+).val:ℝ) := by
  filter_upwards [compare_three hN hβ M hs hδ hd 7, hs hδ hd (by norm_num : (0:ℝ) < 1/2) hj 7,
    Shape.even, Skew.width_limit.eventually_ge_atTop (320 * (M:ℝ)^3)]
    with L hc ht he hL h hh hh' hh₁ i
  have hp := Shape.width_pos L
  have h₀' : 0 ≤ h := (Real.rpow_nonneg hp.le _).trans hh
  have hb : |h^2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ h^2 / 2)]
    nlinarith only [h₀',hh₁]
  have edge (w : ℕ+) (hw : Even w.val) (hl : L.val ≤ w.val) (hu : w.val ≤ 2 * L.val) :=
    subtotal_tail (L := L) hβ hj hl hu (by positivity : 0 ≤ 1/(L.val:ℝ)^7)
      (M := M) (h := h) (fun z hz => (le_div_iff₀' (by positivity)).mpr
        (ht _ _ _ (prism_size M hw hl hu) _ hh hh' z hz)) i
  have e₁ := edge L he le_rfl (by omega)
  have e₂ := subtotal_center (hc h hh hh') (by positivity) j i
  have e₃ := edge (2*L) (even_two_mul L.val) (by change L.val ≤ 2 * L.val; omega) le_rfl
  rw [abs_sub_comm] at e₃
  rw [abs_sub_comm, moment_region, moment_region, ← mul_sub, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hb).trans ?_
  exact (abs_sub_le _ _ _).trans
    ((add_le_add e₁ ((abs_sub_le _ _ _).trans (add_le_add e₂ e₃))).trans (absorb M hL))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
end
