module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Uniform

/-! High field displacement estimates. The shorter distance in the second
bound still contains a growing number of field correlation lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter Displacement
open Stiffness.Slab (torusKernel)

def Separated (N : ℕ+) (β : ℝ) (B : ℕ+) (h₀ : ℝ) : Prop :=
  ∀ {δ t : ℝ} {k : Fin N}, 0 < δ → δ < 1 → 0 < t → k ≠ 0 → ∀ P : ℕ,
    ∀ᶠ L in Shape.widths, ∀ a b d : ℕ+, Selected.Size B.val L a b d →
      ∀ h : ℝ, (L.val:ℝ)^(-2+δ) ≤ h → h ≤ h₀ →
      ∀ z : Torus a b d, t * L.val ≤ (separation z : ℝ) →
        (L.val:ℝ)^P * torusKernel 0 k β h (box a b d) z ≤ 1

def Mesoscopic (N : ℕ+) (β : ℝ) (B : ℕ+) (h₀ : ℝ) : Prop :=
  ∀ {δ t : ℝ} {k : Fin N}, 0 < δ → δ < 1 → 0 < t → k ≠ 0 → ∀ P : ℕ,
    ∀ᶠ L in Shape.widths, ∀ a b d : ℕ+, Selected.Size B.val L a b d →
      ∀ h : ℝ, (L.val:ℝ)^(-2+δ) ≤ h → h ≤ h₀ →
      ∀ z : Torus a b d, t * (L.val:ℝ)^(1-δ/3) ≤ (separation z : ℝ) →
        (L.val:ℝ)^P * torusKernel 0 k β h (box a b d) z ≤ 1

theorem Mesoscopic.separated {N B : ℕ+} {β h₀ : ℝ} (hm : Mesoscopic N β B h₀) :
    Separated N β B h₀ := by
  intro δ t k hδ hd ht hk P
  filter_upwards [hm hδ hd ht hk P] with L hL a b d hsize h hh hh' z hz
  refine hL _ _ _ hsize _ hh hh' z (le_trans ?_ hz)
  have hl : (1:ℝ) ≤ L.val := by exact_mod_cast L.pos
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  exact (Real.rpow_le_rpow_of_exponent_le hl (by linarith only [hδ] : 1-δ/3 ≤ 1)).trans_eq
    (Real.rpow_one _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
