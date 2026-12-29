module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Port

/-! # The horizontal strip above the new floor -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

variable {s W H r q q₀ u v d : ℝ} {x y : ℂ} {R : Reach}

variable {t : ℝ}

abbrev rise (r t : ℝ) : Set ℂ := bed r t r \ bed r t (r/3)

theorem low_strip (hr : 0 < r) (ht : |t| ≤ 1/256) (x : ℂ)
    (hx : |x.re| ≤ 5*r) (hy : |x.im-r/8| ≤ r/1000) :
    (x ∈ bed r t (r/3) ↔ |x.re| < 4*r) ∧ x ∉ rise r t ∪ deep r := by
  have ht' : |t*x.re| ≤ (1/256)*(5*r) := by
    rw [abs_mul]
    exact mul_le_mul ht hx (abs_nonneg _) (by norm_num)
  have hp : 0 < x.im := by linarith only [hr,(abs_le.mp hy).1]
  have he : x.im < r/3 + t*x.re := by linarith only [hr,(abs_le.mp hy).2,(abs_le.mp ht').1]
  exact ⟨⟨fun h => h.1,fun h => ⟨h,hp,he⟩⟩,
    fun h => h.elim (fun h' => h'.2 ⟨h'.1.1,hp,he⟩) fun h' => h'.2.2.not_ge hp.le⟩

theorem base_tip (hr : 0 < r) (ht : |t| ≤ 1/256) (x : ℂ)
    (u : ℝ) (hu : |u| ≤ 4*r) (hx : Close (2*ρ*r) x ⟨u,r/8⟩) :
    (x ∈ bed r t (r/3) ↔ -4*r < x.re ∧ x.re < 4*r) ∧ x ∉ rise r t ∪ deep r := by
  have hx₁ : |x.re-u| < 2*ρ*r := hx.1
  have hx₂ : |x.im-r/8| < 2*ρ*r := hx.2
  unfold ρ at hx₁ hx₂
  have hh := low_strip hr ht x (abs_le.mpr
    ⟨by linarith only [hr,(abs_lt.mp hx₁).1,(abs_le.mp hu).1],
      by linarith only [hr,(abs_lt.mp hx₁).2,(abs_le.mp hu).2]⟩) (by linarith only [hx₂,hr])
  exact ⟨hh.1.trans (by rw [abs_lt,neg_mul]),hh.2⟩

theorem base_west (hr : 0 < r) (ht : |t| ≤ 1/256) (x : ℂ)
    (hx : Close (2*ρ*r) x ⟨-4*r,r/8⟩) :
    (x ∈ bed r t (r/3) ↔ -4*r < x.re) ∧ x ∉ rise r t ∪ deep r := by
  have hh := base_tip hr ht x (-4*r)
    (by rw [neg_mul,abs_neg,abs_of_pos (by positivity)]) hx
  have hl : |x.re- -4*r| < 2*ρ*r := hx.1
  unfold ρ at hl
  exact ⟨hh.1.trans (and_iff_left (by linarith only [(abs_lt.mp hl).2,hr])),hh.2⟩

theorem base_east (hr : 0 < r) (ht : |t| ≤ 1/256) (x : ℂ)
    (hx : Close (2*ρ*r) x ⟨4*r,r/8⟩) :
    (x ∈ bed r t (r/3) ↔ x.re < 4*r) ∧ x ∉ rise r t ∪ deep r := by
  have hh := base_tip hr ht x (4*r) (by rw [abs_of_pos (by positivity)]) hx
  have hl : |x.re-4*r| < 2*ρ*r := hx.1
  unfold ρ at hl
  exact ⟨hh.1.trans (and_iff_right (by linarith only [(abs_lt.mp hl).1,hr])),hh.2⟩

theorem below (hr : 0 < r) (ht : |t| ≤ 1/256)
    (hx : x ∈ bed r t r) : 0 < x.im ∧ x.im < 2*r ∧ -(r/64) ≤ t*x.re := by
  have hp := mul_le_mul ht hx.1.le (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hp
  exact ⟨hx.2.1,by linarith only [hr,(abs_le.mp hp).2,hx.2.2],
    by linarith only [(abs_le.mp hp).1]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit
end
