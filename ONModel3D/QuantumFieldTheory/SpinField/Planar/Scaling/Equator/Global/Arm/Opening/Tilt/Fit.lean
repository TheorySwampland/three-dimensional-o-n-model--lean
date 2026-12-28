module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Center.Present
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Tilt.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Tilt.Location
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Recovering the two residual strips in tangent coordinates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}
variable {s t : ℝ} {j : Side}

namespace Tilt

variable (g : Tilt s) (j : Side)

open Center

/-- The other side is not changed during this sequence of tests. -/
structure Half (j : Side) (r l s : ℝ) (A B : Set ℂ) : Prop where
  left : ∀ z, 0 < along j z → (z ∈ A ↔ z ∈ Center.first r l s)
  right : ∀ z, 0 < along j z → (z ∈ B ↔ z ∈ home r l)
  active : ∀ z ∈ B \ A, 0 < along j z

theorem region (hr : 0 < r) (hl : 7*s ≤ l) (hz : z ∈ Leg.room r s) :
    g.chart j z ∈ patch r l := by
  obtain ⟨hx,hx',hy⟩ := g.location j hr hz
  have hv : |(g.chart j z).re| < l*r := by
    rw [← along_abs j,abs_of_pos hx]
    exact hx'.trans_le (mul_le_mul_of_nonneg_right hl hr.le)
  have he := mul_le_mul_of_nonneg_right g.small hr.le
  rw [abs_lt] at hy
  exact ⟨⟨abs_lt.mpr ⟨by linarith only [hy,he,hr],by linarith only [hy,he,hr]⟩,
    abs_lt.mp hv⟩,show 0 < (g.chart j z).im by linarith only [hy,he,hr]⟩

theorem inward (hr : 0 < r) (hl : 7*s ≤ l) (hz : z ∈ (Leg.panel r s).lower) :
    g.chart j z ∈ Center.first r l s := by
  obtain ⟨hy,hy',_⟩ := Leg.below hr g.positive hz
  have hv := Leg.zone_room hr g.positive hz.1.1
  have hm := g.region j hr hl hv
  rcases lt_or_ge z.re (5*s*r) with hx|hx
  · have hd := Leg.inside hr g.positive g.small hz.1.1 (hy' hx)
    exact present hr g.positive g.small ⟨hm,disk.mpr (by rw [g.norm]; exact hd)⟩
      (Or.inr (Or.inr (g.deep j hr hv hx (hy' hx))))
  have hp := mul_pos g.positive hr
  have hq := (g.location j hr hv).1
  refine overhang hr g.positive g.small hm ?_ ?_
  · rw [← along_abs j,abs_of_pos hq]
    linarith only [(g.shift j hr hv).2,hx,hp]
  rw [vertical]
  have hi : 0 < z.im := by
    linarith only [(abs_lt.mp hv.2.2).1,mul_le_mul_of_nonneg_right g.small hr.le,hr]
  linarith only [hy,mul_le_mul_of_nonneg_right g.le_one hi.le,
    mul_lt_mul_of_pos_left hv.2.1 g.positive,mul_pos (sq_pos_of_pos g.positive) hr]

theorem fit (hr : 0 < r) (hl : 7*s ≤ l) (h : Half j r l s A B) :
    Leg.Fit r s (g.chart j ⁻¹' patch r l) (g.chart j ⁻¹' A) (g.chart j ⁻¹' B) := by
  refine ⟨fun _ hz => g.region j hr hl hz,?_,?_,?_,?_⟩
  · intro z hz hb
    have hh := (h.right _ (g.location j hr hz).1).mp hb
    have hw := disk.mp hh.2
    rw [g.norm] at hw
    exact (Complex.im_le_norm z).trans_lt hw
  · intro z hz
    have hp := h.active (g.chart j z) hz
    have hb := (h.right _ hp).mp hz.1
    have ha := mt (h.left _ hp).mpr hz.2
    obtain ⟨hx,hx',hy⟩ := lost hr g.positive g.small ⟨hb,ha⟩
    rw [← along_abs j,abs_of_pos hp] at hx hx'
    exact g.missing j hr (disk.mp hb.2) hx hx'.le hy
  · intro z hz
    have hp := (g.location j hr (Leg.zone_room hr g.positive hz.1.1)).1
    exact (h.left _ hp).mpr (g.inward j hr hl hz)
  intro z hz hx hn
  have hp := (g.location j hr hz).1
  apply (h.left _ hp).mpr
  refine present hr g.positive g.small ⟨g.region j hr hl hz,disk.mpr ?_⟩
    (Or.inr (Or.inl ?_))
  · rwa [g.norm]
  rw [← along_abs j,abs_of_pos hp]
  linarith only [(g.shift j hr hz).1,hx,mul_pos g.positive hr]

end Tilt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
