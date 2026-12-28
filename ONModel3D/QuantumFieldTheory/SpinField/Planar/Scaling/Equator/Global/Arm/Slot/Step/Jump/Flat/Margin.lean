module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Layout
import Mathlib.Tactic.Linarith

/-! # Where the two threshold conventions can disagree

Every disagreement left outside the central observation lies
strictly inside the smaller observation. This includes sites on the
zero threshold and sites on either vertical edge of the wider band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

theorem mismatch (h : Test F) (hz : z ∈ (broad F).flatZone)
    (hn : z ∉ (broad F).flatBand) (hx : 2*F.R/3 ≤ F.x z)
    (ha : |F.y z| ≤ 4*F.e) (hb : |F.y z - c| ≤ 4*F.e) :
    z ∈ (relay F c).flatBand := by
  have hu : 5*F.R/4 ≤ F.x z := by
    by_contra! h'
    apply hn
    refine ⟨hz,?_,?_⟩
    · change |F.x z| < 5*F.R/4
      rwa [abs_of_nonneg (by linarith only [hx,h.width] : 0 ≤ F.x z)]
    change |F.y z| < 5*F.e
    linarith only [ha,h.positive]
  have hv := (broad_range hz).2
  have hy : |(relay F c).x z| < F.R/3 := by
    rw [relay_x,abs_lt]
    constructor <;> linarith only [hu,hv,h.width]
  have ht : |(relay F c).y z| < 5*F.e := by
    rw [relay_y]
    linarith only [hb,h.positive]
  refine ⟨⟨?_,?_⟩,hy,ht⟩
  · change |(relay F c).x z| < 6*(F.R/3)/5
    linarith only [hy,h.width]
  change |(relay F c).y z| < 4*(F.R/3)
  linarith only [ht,h.width,h.thin]

theorem threshold (h : Test F) (hc : |c| ≤ 4*F.e)
    (hg : ∀ x, F.graph x = if x < 2*F.R/3 then 0 else c)
    (hz : z ∈ (broad F).flatZone) (hn : z ∉ (broad F).flatBand)
    (hq : z ∉ (relay F c).flatBand) :
    F.y z < 0 ↔ F.y z < F.graph (F.x z) := by
  rw [hg]
  split_ifs with hx
  · rfl
  obtain ⟨hl,hr⟩ := abs_le.mp hc
  constructor <;> intro hu <;> by_contra! hv <;>
    apply hq <;> apply mismatch h hz hn (le_of_not_gt hx) <;>
      rw [abs_le] <;> constructor <;> linarith only [hu,hv,hl,hr,h.positive]

theorem relay_level (hg : ∀ x, F.graph x = if x < 2*F.R/3 then 0 else c)
    (hz : z ∈ (relay F c).flatZone) :
    F.y z < F.graph (F.x z) ↔ (relay F c).y z < 0 := by
  have h' := (relay_range hz).1
  have h'' := (relay_range hz).2
  rw [hg,ite_eq_right (by linarith only [h',h'']),relay_y,sub_lt_zero]

theorem relay_lower (h : Test F) (hc : |c| ≤ 4*F.e)
    (hg : ∀ x, F.graph x = if x < 2*F.R/3 then 0 else c) :
    (relay F c).flatLower ⊆ F.lower \ (relay F c).flatBand := by
  rintro z ⟨⟨hz,hy⟩,hn⟩
  exact ⟨⟨⟨relay_zone h hc hz,(relay_level hg hz).mpr hy⟩,
    disjoint_left.mp (relay_outside F c) hz⟩,hn⟩

theorem relay_upper (h : Test F) (hc : |c| ≤ 4*F.e)
    (hg : ∀ x, F.graph x = if x < 2*F.R/3 then 0 else c) :
    (relay F c).flatUpper ⊆ F.upper \ (relay F c).flatBand := by
  rintro z ⟨⟨hz,hy⟩,hn⟩
  exact ⟨⟨⟨relay_zone h hc hz,le_of_not_gt fun ht => hy.not_gt ((relay_level hg hz).mp ht)⟩,
    disjoint_left.mp (relay_outside F c) hz⟩,hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat
end
