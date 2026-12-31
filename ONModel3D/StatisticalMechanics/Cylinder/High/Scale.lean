module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Separated

/-! Absorbing a fixed lower field multiplier by decreasing the exponent.
The resulting separation scale is the one used in upper field comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter Displacement
open Stiffness.Slab (torusKernel)

variable {N B : ℕ+} {β h₀ δ c t : ℝ} {k : Fin N}

theorem Mesoscopic.scaled (hm : Mesoscopic N β B h₀) (hδ : 0 < δ) (hd : δ < 1)
    (hc : 0 < c) (ht : 0 < t) (hk : k ≠ 0) (P : ℕ) :
    ∀ᶠ L in Shape.widths, ∀ a b d : ℕ+, Selected.Size B.val L a b d →
      ∀ h : ℝ, c * (L.val:ℝ)^(-2+δ) ≤ h → h ≤ h₀ →
      ∀ z : Torus a b d, t * (L.val:ℝ)^(1-δ/4) ≤ (separation z : ℝ) →
        (L.val:ℝ)^P * torusKernel 0 k β h (box a b d) z ≤ 1 := by
  have hg : Tendsto (fun L : ℕ+ => (L.val:ℝ)) Shape.widths atTop :=
    (tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop).mono_left inf_le_left
  have hw := hm (show 0 < 3*δ/4 by positivity) (by linarith only [hd]) ht hk P
  rw [show 1 - 3*δ/4/3 = 1-δ/4 by ring] at hw
  filter_upwards [hw,hg.eventually ((tendsto_rpow_atTop
    (show 0 < δ/4 by positivity)).eventually_ge_atTop (1/c))]
    with L hL hl a b d hs h hh hh' z hz
  apply hL _ _ _ hs _ _ hh' z hz
  have hp : 0 < (L.val:ℝ) := Nat.cast_pos.mpr L.pos
  rw [div_le_iff₀ hc,mul_comm] at hl
  refine le_trans ?_ hh
  rw [show -2+δ = (-2+3*δ/4)+δ/4 by ring,Real.rpow_add hp (-2+3*δ/4) (δ/4),mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) hl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
