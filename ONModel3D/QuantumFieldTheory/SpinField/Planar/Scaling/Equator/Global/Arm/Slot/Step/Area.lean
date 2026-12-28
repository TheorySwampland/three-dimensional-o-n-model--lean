module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Location
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Cubic area of a truncated tip

At scale l the tangential width is bounded by l r and the
normal thickness by l² r. This gives a lattice estimate all the
way down to widths of order one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {a c : ℝ} {d : Side}

theorem strip_area (hr : 0 ≤ r) (ha : a ≤ c) :
    volume.real (strip r a c) = (c-a) * (2*r) := by
  have he : strip r a c =
      Complex.measurableEquivRealProd ⁻¹' (Ioo a c ×ˢ Ioo (-r) r) := by
    ext z
    exact ⟨fun h => ⟨h.2,abs_lt.mp h.1⟩,fun h => ⟨abs_lt.mpr h.2,h.1⟩⟩
  rw [he,measureReal_def,Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    ← measureReal_def]
  change (volume.prod volume).real (Ioo a c ×ˢ Ioo (-r) r) = _
  rw [measureReal_prod_prod,Real.volume_real_Ioo,Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr ha),max_eq_left (by linarith : 0 ≤ r - -r)]
  ring

theorem rim_area (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1) (ha : c - a = l*r) :
    volume.real (strip r a c \ strip (r-l^2*r) a c) = 2*l^3*r^2 := by
  have h₁ : l^2 ≤ 1 := by nlinarith only [hl,hu]
  have h₂ : 0 ≤ r-l^2*r := sub_nonneg.mpr (mul_le_of_le_one_left hr.le h₁)
  have h₃ : a ≤ c := sub_nonneg.mp ((mul_pos hl hr).le.trans_eq ha.symm)
  have h₄ : strip (r-l^2*r) a c ⊆ strip r a c :=
    fun _ h => ⟨h.1.trans_le (sub_le_self _ (by positivity)),h.2⟩
  rw [measureReal_sdiff h₄ (window_strip ..).measurable
    (window_strip ..).bounded.measure_lt_top.ne,
    strip_area hr.le h₃,strip_area h₂ h₃,ha]
  ring

theorem tip_area (d : Side) (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1) :
    volume.real (tip d r l) ≤ 2*l^3*r^2 := by
  let p : ℝ := match d with | .west => -(l*r) | .east => 0
  let q : ℝ := match d with | .west => 0 | .east => l*r
  have he : q - p = l*r := by cases d <;> simp [p,q]
  have h : tip d r l ⊆ strip r p q \ strip (r-l^2*r) p q := by
    intro z hz
    obtain ⟨hy,hc,hx⟩ := mem_tip.mp hz
    have h₁ := (chord_pos hy).trans_le hc
    have h₂ := depth hr hz
    refine ⟨⟨hy,?_⟩,fun h => ?_⟩
    · cases d <;> simp only [p,q,along] at h₁ hx ⊢ <;>
        constructor <;> linarith only [h₁,hx]
    linarith only [h.1,h₂]
  exact (measureReal_mono h ((window_strip ..).sdiff (window_strip ..)).bounded.measure_lt_top.ne
    ).trans_eq (rim_area hr hl hu he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
