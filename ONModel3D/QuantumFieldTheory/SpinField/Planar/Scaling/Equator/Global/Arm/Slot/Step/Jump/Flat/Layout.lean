module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Definition
import Mathlib.Tactic.Linarith

/-! # Two straight frames around a single step

A wider frame covers the original observed set. A shorter
frame on the far side of the step buys a change of conditioning
throughout the right margin of that wider frame. -/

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

def broad (F : Frame) : Frame :=
  { F with R := 5*F.R/4, e := 5*F.e, graph := 0 }

def relay (F : Frame) (c : ℝ) : Frame :=
  { F with a := F.a + 3*F.R/2, b := F.b + c, R := F.R/3, e := 5*F.e, graph := 0 }

theorem broad_x (F : Frame) (z : ℂ) : (broad F).x z = F.x z := rfl

theorem broad_y (F : Frame) (z : ℂ) : (broad F).y z = F.y z := rfl

theorem relay_x (F : Frame) (c : ℝ) (z : ℂ) :
    (relay F c).x z = F.x z - 3*F.R/2 := by
  simp only [Frame.x,relay,sub_add_eq_sub_sub]

theorem relay_y (F : Frame) (c : ℝ) (z : ℂ) :
    (relay F c).y z = F.y z - c := by
  simp only [Frame.y,relay,sub_add_eq_sub_sub]

theorem broad_zone (F : Frame) : (broad F).flatZone ⊆ F.zone := by
  rintro z ⟨hx,hy⟩
  change |F.x z| < 6*(5*F.R/4)/5 at hx
  change |F.y z| < 4*(5*F.R/4) at hy
  exact ⟨by linarith only [hx,abs_nonneg (F.x z)],
    by linarith only [hy,abs_nonneg (F.y z)]⟩

theorem broad_range (hz : z ∈ (broad F).flatZone) :
    -(3*F.R/2) < F.x z ∧ F.x z < 3*F.R/2 := by
  have h : |F.x z| < 6*(5*F.R/4)/5 := hz.1
  exact abs_lt.mp (by linarith only [h])

theorem relay_range (hz : z ∈ (relay F c).flatZone) :
    F.R < F.x z ∧ F.x z < 2*F.R := by
  have h : |(relay F c).x z| < 6*(F.R/3)/5 := hz.1
  rw [relay_x] at h
  obtain ⟨hu,hv⟩ := abs_lt.mp h
  constructor <;> linarith only [hu,hv]

theorem relay_zone (h : Test F) (hc : |c| ≤ 4*F.e) :
    (relay F c).flatZone ⊆ F.zone := by
  intro z hz
  obtain ⟨hu,hv⟩ := relay_range hz
  have ha : |(relay F c).y z| < 4*(F.R/3) := hz.2
  rw [relay_y] at ha
  have hb := abs_sub_abs_le_abs_sub (F.y z) c
  exact ⟨by rw [abs_of_pos (h.width.trans hu)]; exact hv,
    by linarith only [hb,ha,hc,h.thin,h.width]⟩

theorem relay_outside (F : Frame) (c : ℝ) : Disjoint (relay F c).flatZone F.band :=
  disjoint_left.mpr fun _ hz hx =>
    (relay_range hz).1.not_ge (le_of_lt (abs_lt.mp hx.2.1).2)

theorem broad_covers (h : Test F) : F.band ⊆ (broad F).flatBand := by
  obtain ⟨c,hc,hg⟩ := h.graph
  rintro z ⟨hz,hx,hy⟩
  have hp : |F.graph (F.x z)| ≤ 4*F.e := by
    rw [hg]
    split_ifs
    · rw [abs_zero]; exact mul_nonneg (by norm_num) h.positive.le
    exact hc
  have hu : |F.y z| < 5*F.e := by
    linarith only [abs_sub_abs_le_abs_sub (F.y z) (F.graph (F.x z)),hp,hy]
  change (|F.x z| < 6*(5*F.R/4)/5 ∧ |F.y z| < 4*(5*F.R/4)) ∧
    |F.x z| < 5*F.R/4 ∧ |F.y z| < 5*F.e
  exact ⟨⟨by linarith only [hx,h.width],by linarith only [hu,h.thin,h.width]⟩,
    by linarith only [hx,h.width],hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat
end
