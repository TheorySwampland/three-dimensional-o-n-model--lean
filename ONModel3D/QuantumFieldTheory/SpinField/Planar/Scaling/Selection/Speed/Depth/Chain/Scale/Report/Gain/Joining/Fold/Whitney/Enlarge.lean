module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Reindex
import Mathlib.Tactic.Positivity

/-! Enlarge only the error scale by the displacement. The retained graph mask and the common depth remain those of the original scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1400000

open Filter Asymptotics Meet Meet.Weight Finset
open Selection.Path Selection.Path.Series
open scoped Topology

variable {X E R Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup R] [NormedSpace ℝ R]
    {l : Filter ℕ} {w v A : ℕ → ℝ} {N : ℕ → ℕ} {d : ℕ → X}
    {T : Space Ω E R} {Z Y : ℕ → E}
    {p q : Family ℕ X E} {P Q : ℕ → ℕ → Family ℕ X E}
    {C C' : ℕ → ℕ → E →L[ℝ] E}

theorem enlarge (h : Meet.Depth l w p Z C P) (hw : PositiveScale l w)
    (hv : PositiveScale l v) (h₁ : w =O[l] v) (h₂ : v =O[l] w) :
    Meet.Depth l v p Z C P where
  bounded := h.bounded
  continuous := h.continuous
  stationary n := (h.stationary n).mono fun _ ht => ht.trans (h₁.pow n)
  exterior i n := (h.exterior i n).mono fun _ ht => ht.trans (h₁.pow n)
  coarse B := by
    obtain ⟨b,hb⟩ := h.coarse B
    obtain ⟨K,hK,hk⟩ := (h₂.pow b).exists_pos
    refine ⟨b,?_⟩
    filter_upwards [hb] with D hd i
    obtain ⟨L,hL,he⟩ := hd i
    refine ⟨K*L,mul_pos hK hL,?_⟩
    filter_upwards [he,hk.bound,hw.pos,hv.pos] with s hs hk' h₃ h₄
    rw [Real.norm_of_nonneg (pow_nonneg h₃.le b),Real.norm_of_nonneg (pow_nonneg h₄.le b)] at hk'
    exact (mul_le_mul_of_nonneg_left hk' (norm_nonneg _)).trans
      ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hs hK.le))
  refine B i n := (h.refine B i n).mono fun _ ht => ht.trans (h₁.pow n)

theorem compare (hp : Estimate l w p Z C P) (hq : Estimate l w q Y C' Q)
    (hw : PositiveScale l w) (hd : d =O[l] w)
    (he : Move.Common l w d P Q) : Move.Translates l w d p q := by
  have hs : Small l d w := ⟨hd.trans_tendsto hw.zero,hw.zero,hw.pos.mono fun _ h => h.le⟩
  have hv := hs.positive hw.pos (by decide : 0 < 1)
  have h₁ : w =O[l] scale d w 1 := by
    refine IsBigO.of_norm_eventuallyLE ?_
    filter_upwards [hw.pos] with s h₀
    rw [Real.norm_of_nonneg h₀.le,scale,pow_one]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have h₂ := Move.scale_bound hw.zero hd (by decide : 0 < 1)
  have h₃ : ∀ᶠ s in l, ‖d s‖ ≤ scale d w 1 s :=
    hs.nonneg.mono fun _ hi => le_add_of_nonneg_right (pow_nonneg hi _)
  refine Move.Translates.of_scale (Move.of_depth
    (enlarge (hp.depth_bounds hw) hw hv h₁ h₂)
    (enlarge (hq.depth_bounds hw) hw hv h₁ h₂) hv h₃ ?_) h₂
  intro k n
  filter_upwards [he k n] with b hb
  filter_upwards [hb] with D hD
  filter_upwards [hD] with m hm
  exact hm.trans ((h₁.pow n).comp_tendsto tendsto_fst)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
