module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Algebra

/-! The basic denominator factors of the path are at least
one. Their reciprocals and logarithms have the same kind of
uniform variation as the original factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

namespace Regular

variable {f : Chart → Point 2 → ℝ}

theorem inv (hf : Regular f) (h : ∀ p y, 1 ≤ f p y) :
    Regular (fun p y => (f p y)⁻¹) := by
  obtain ⟨P,hp,hh⟩ := hf
  refine ⟨_,hp,fun p => ⟨?_,?_⟩⟩
  · intro y hy
    have ha := zero_lt_one.trans_le (h p y)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact (inv_le_one_of_one_le₀ (h p y)).trans ((h p y).trans
      ((le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans ((hh p).1 _ hy))))
  intro y hy z hz
  have ha := zero_lt_one.trans_le (h p y)
  have hb := zero_lt_one.trans_le (h p z)
  refine le_trans ?_ ((hh p).2 _ hy _ hz)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,inv_sub_inv ha.ne' hb.ne',abs_div,abs_sub_comm,
    abs_of_pos (mul_pos ha hb)]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le (h p y) (h p z))

theorem log_move {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    log a - log b ≤ |a-b| := by
  have hp := zero_lt_one.trans_le ha
  have hq := zero_lt_one.trans_le hb
  rw [← log_div hp.ne' hq.ne']
  refine (log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
  rw [div_sub_one hq.ne']
  exact ((le_abs_self _).trans (abs_div _ _).le).trans (by
    rw [abs_of_pos hq]; exact div_le_self (abs_nonneg _) hb)

theorem logarithm (hf : Regular f) (h : ∀ p y, 1 ≤ f p y) :
    Regular (fun p y => log (f p y)) := by
  obtain ⟨P,hp,hh⟩ := hf
  refine ⟨_,hp,fun p => ⟨?_,?_⟩⟩
  · intro y hy
    rw [Real.norm_of_nonneg (log_nonneg (h p y))]
    exact (log_le_sub_one_of_pos (zero_lt_one.trans_le (h p y))).trans
      ((sub_le_self _ zero_le_one).trans ((le_abs_self _).trans
        ((Real.norm_eq_abs _).ge.trans ((hh p).1 _ hy))))
  intro y hy z hz
  refine le_trans ?_ ((hh p).2 _ hy _ hz)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_le_iff]
  exact ⟨log_move (h p y) (h p z),by rw [abs_sub_comm (f p y)]; exact log_move (h p z) (h p y)⟩

theorem divide {g : Chart → Point 2 → ℝ} (hf : Regular f) (hg : Regular g)
    (h : ∀ p y, 1 ≤ g p y) :
    Regular (fun p y => f p y / g p y) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

end Regular

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
