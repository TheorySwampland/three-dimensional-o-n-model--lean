module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Arc
import Mathlib.Tactic.Linarith

/-! # Matching the buffer partition inside a tangency frame

On the arc side, points above the graph are already in the
smaller tip or outside the strip. On the straight side, all points
below it belong to the disk, the shell or the retained wing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole}

theorem chord_switch {s : ℝ} (hs : 0 ≤ s) :
    s < chord r z.im ↔ |z.im| < chord r s := by
  rw [chord,chord,Real.lt_sqrt hs,Real.lt_sqrt (abs_nonneg _),sq_abs]
  constructor <;> intro h <;> linarith only [h]

theorem base_disk (hx : 0 < along d z) (hy : |z.im| < r)
    (hc : along d z < chord r z.im) : z ∈ base d r l := by
  have hw : |z.re| < chord r z.im := by rw [← along_abs d,abs_of_pos hx]; exact hc
  have hd : z ∈ D r := ⟨hy,by simpa using (abs_lt.mp hw).1,
    by simpa using (abs_lt.mp hw).2⟩
  cases d <;> exact Or.inl hd

theorem base_wing (hr : 0 < r) (hl : 0 < l) (hx : along d z < 3*l*r/2)
    (hy : |z.im| < r) (hc : l*r ≤ along d z) : z ∈ base d r l := by
  have hh := mul_pos hl hr
  have hp := chord_pos hy
  by_cases hd : z ∈ D r
  · cases d <;> exact Or.inl hd
  cases d <;> simp only [along] at hx hc
  · exact Or.inr ⟨⟨⟨hy,by linarith only [hx,hp,hh],by linarith only [hc,hp,hh]⟩,hd⟩,
      show z.re ≤ -(l*r) by linarith only [hc]⟩
  exact Or.inr ⟨⟨⟨hy,by linarith only [hc,hp,hh],by linarith only [hx,hp,hh]⟩,hd⟩,hc⟩

theorem below (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/4) (hz : z ∈ (patch d p r l).zone)
    (h : rise p z < arc r l (along d z)) : z ∈ piece d p r l ∪ base d r l := by
  obtain ⟨hx,hx',hy,_⟩ := zone_range hr hu hz
  have he : rise p z = |z.im| := by rw [← rise_abs p,abs_of_pos hy]
  rw [he,arc] at h
  split_ifs at h with ha
  · have hh : |along d z| < r := by
      rw [abs_of_pos hx]
      linarith only [ha,mul_le_mul_of_nonneg_right hu hr.le,hr]
    exact Or.inr (base_disk hx (h.trans_le (chord_le hh))
      ((chord_switch hx.le).mpr h))
  rcases lt_or_ge (along d z) (chord r z.im) with hc|hc
  · exact Or.inr (base_disk hx h hc)
  rcases lt_or_ge (along d z) (l*r) with h'|h'
  · exact Or.inl ⟨mem_shell.mpr ⟨h,hc,le_of_not_gt ha,h'⟩,hy⟩
  exact Or.inr (base_wing hr hl hx' h h')

theorem above (hr : 0 < r) (hu : l ≤ 1/4) (hz : z ∈ (patch d p r l).zone)
    (h : arc r l (along d z) ≤ rise p z) : z ∈ opposite d r l := by
  obtain ⟨hx,hx',hy,hy'⟩ := zone_range hr hu hz
  have he : rise p z = |z.im| := by rw [← rise_abs p,abs_of_pos hy]
  rw [he] at h hy'
  rcases lt_or_ge |z.im| r with h'|h'
  · rw [arc] at h
    split_ifs at h with ha
    · exact Or.inr (mem_tip.mpr ⟨h',le_of_not_gt
        (fun hs => not_lt_of_ge h ((chord_switch hx.le).mp hs)),ha⟩)
    exact (not_lt_of_ge h h').elim
  have ha : |z.re| < 2*r := by
    rw [← along_abs d,abs_of_pos hx]
    linarith only [hx',mul_le_mul_of_nonneg_right hu hr.le,hr]
  exact Or.inl ⟨⟨hy',abs_lt.mp ha⟩,fun h₁ => not_lt_of_ge h' h₁.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
