module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Action
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Influence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The influence of one fine letter tends to zero even after
multiplication by the square root of the cell volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry

open Critical Filter Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match Recovery.Letter.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {D : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)} {B Δ : ℝ}
    (ψ : RealTest) (f : I → RealTest) (g : J → RealTest)

theorem influence_bound (hD : Draw.Stable D B) (Δ : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ m, Omit.Influence (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
      (Noise.height C Δ m) := by
  obtain ⟨W,hw⟩ := Stair.weights (Tag.menu ψ f) g
  have hb := hD.nonneg
  refine ⟨B * (2 * |W|),by positivity,fun m i x y hxy => ?_⟩
  let a := Classical.choice (D 0).nonempty
  let F := Draw.signals m (Tag.mark (A := A)) ((width m:ℝ)^Δ)
    (Mask.coefficient m (Tag.menu ψ f) g) (Stair.color J Prod.snd)
  have he : Noise.height (B * (2 * |W|)) Δ m = B * (2 * Noise.height |W| Δ m) := by
    unfold Noise.height
    ring
  rw [he]
  change Draw.variation (D (F (Omit.pad a x))) (D (F (Omit.pad a y))) ≤ _
  refine (hD.bound _ _).trans (mul_le_mul_of_nonneg_left ?_ hb)
  refine (pi_norm_le_iff_of_nonneg (by unfold Noise.height; positivity)).mpr fun s => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact Omit.reading (Δ := Δ) (W := |W|) (w := Stair.coefficient m (Tag.menu ψ f) g s)
    (fun k hk => (hw m s k hk).trans
      (div_le_div_of_nonneg_right (le_abs_self W) (by positivity))) _ a i x y hxy

theorem influence (hD : Draw.Stable D B) (hΔ : Δ < 3/2) (C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∃ κ : ℝ, 0 ≤ κ ∧ C * κ * (width m:ℝ)^(3/2:ℝ) ≤ 1 ∧
      Omit.Influence (Lookup.channel ψ f g m ((width m:ℝ)^Δ) D) κ := by
  obtain ⟨U,hU,hu⟩ := influence_bound ψ f g hD Δ
  have hl := (Mask.height_limit U (show Δ + 3/2 < 3 by linarith)).const_mul C
  rw [mul_zero] at hl
  filter_upwards [hl.eventually_le_const one_pos] with m hm
  refine ⟨_,by unfold Noise.height; positivity,?_,hu m⟩
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  rw [Noise.height,Real.rpow_add hw] at hm
  simpa only [Noise.height,mul_assoc] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry
