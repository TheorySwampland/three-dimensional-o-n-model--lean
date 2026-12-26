module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Weight

/-! The two opposite conditional tilts satisfy the crossing inequality on their common box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum tableSum_pos complement integral_complement)
open Moderate.Exchange (tableRatio tableGain one_le_tableRatio continuous_tableRatio)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {d : V → ℝ} {u v : E → V} {J s : E → ℝ}
  {f g : (V → ℝ) → ℝ}

open Transport (Cross)
open Moderate.Coupling (tableSum_lattice)
open Moderate.Exchange (tableRatio_mono)

omit [Fintype V] in
theorem sub_bounds (d w z : V → ℝ) :
    d - (w ⊔ z) = (d-w) ⊓ (d-z) ∧ d - (w ⊓ z) = (d-w) ⊔ (d-z) := by
  constructor <;> ext i <;>
    simp only [Pi.sub_apply,Pi.sup_apply,Pi.inf_apply] <;>
    rcases le_total (w i) (z i) with h|h <;>
    simp [sup_eq_right.mpr h,sup_eq_left.mpr h,inf_eq_left.mpr h,inf_eq_right.mpr h,
      sup_eq_right.mpr (sub_le_sub_left h (d i)),sup_eq_left.mpr (sub_le_sub_left h (d i)),
      inf_eq_left.mpr (sub_le_sub_left h (d i)),inf_eq_right.mpr (sub_le_sub_left h (d i))]

theorem base_lattice (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (d w z : V → ℝ) :
    base u v J d w * base u v J d z ≤ base u v J d (w ⊔ z) * base u v J d (w ⊓ z) := by
  have hh (y) := (tableSum_pos (u := u) (v := v) (J := J) y).le
  unfold base
  rw [(sub_bounds d w z).1,(sub_bounds d w z).2,mul_mul_mul_comm,
    mul_mul_mul_comm (tableSum _ _ _ (w ⊔ z)),mul_comm (tableSum _ _ _ (w ⊔ z))]
  exact mul_le_mul (tableSum_lattice hJ w z) (tableSum_lattice hJ _ _)
    (mul_nonneg (hh _) (hh _)) (mul_nonneg (hh _) (hh _))

theorem plus_cross (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (s : E → ℝ) (d : V → ℝ) :
    Cross (Set.Icc 0 d) (plus u v J s d) (minus u v J s d) := by
  intro w _ z _
  have hr (y) := zero_le_one.trans (one_le_tableRatio (u := u) (v := v) hJ s y)
  have hb (y) : 0 ≤ base u v J d y :=
    mul_nonneg (tableSum_pos _).le (tableSum_pos _).le
  simp only [minus,plus,base_flip]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (base u v J d (w ⊔ z))]
  exact mul_le_mul (base_lattice u v hJ d w z)
    (mul_le_mul (tableRatio_mono hJ s le_sup_left)
      (tableRatio_mono hJ s (sub_le_sub_left inf_le_right _)) (hr _) (hr _))
    (mul_nonneg (hr _) (hr _)) (mul_nonneg (hb _) (hb _))

theorem normalize_cross (h : Box d) (hf : Weight d f) (hg : Weight d g)
    (hc : Cross (Set.Icc 0 d) f g) :
    Cross (Set.Icc 0 d) (density d f) (density d g) := by
  intro w hw z hz
  unfold density
  rw [div_mul_div_comm,div_mul_div_comm]
  exact div_le_div_of_nonneg_right (hc w hw z hz)
    (mul_nonneg (hf.normalizer h).le (hg.normalizer h).le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split
end
