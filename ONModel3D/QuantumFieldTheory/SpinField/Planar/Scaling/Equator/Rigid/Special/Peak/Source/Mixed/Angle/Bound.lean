module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Growth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Multiplication by the ninth power bounds the punctured
function. On a real ray the third power suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f : ℂ → ℂ} {t : ℂ} {C : ℝ}

theorem ninth (ht : 0 ≤ t.re) (hn : t ≠ 0)
    (h : ‖angular f t‖ * (‖t‖^2+t.re)^6 ≤ C*‖t‖^3) :
    ‖t‖^9*‖angular f t‖ ≤ C := by
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hn) 3)
  calc
    _ = ‖angular f t‖ * (‖t‖^2)^6 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
      (le_add_of_nonneg_right ht) _) (norm_nonneg _)).trans h

theorem Slice.bounded (h : Slice f) :
    ∃ C : ℝ, ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ 1 → ‖t‖^9*‖angular f t‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.growth
  refine ⟨C*4^3,fun t hn hu => ?_⟩
  rcases le_total 0 t.re with ht|ht
  · exact ninth ht hn (estimate hC hb ht hn hu)
  have hm : 0 ≤ (-t).re := by rw [neg_re]; exact neg_nonneg.mpr ht
  have hv := neg_ne_zero.mpr hn
  have hx := ninth hm hv (estimate hC hb hm hv (by rwa [norm_neg]))
  rwa [norm_neg,h.flip] at hx

theorem Slice.real_bound (h : Slice f) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → r^3*‖angular f r‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.growth
  refine ⟨C*4^3,fun r hr hu => ?_⟩
  have ht := estimate hC hb (t := (r:ℂ)) (by simpa using hr.le)
    (ofReal_ne_zero.mpr hr.ne') (by simpa [abs_of_pos hr] using hu)
  rw [norm_real,Real.norm_eq_abs,abs_of_pos hr,ofReal_re] at ht
  apply le_of_mul_le_mul_right _ (pow_pos hr 3)
  calc
    _ = ‖angular f r‖ * r^6 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le
      (le_add_of_nonneg_left (sq_nonneg r)) _) (norm_nonneg _)).trans ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
