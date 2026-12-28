module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Cut
import Mathlib.Tactic.Linarith

/-! The finite lattice annuli range from the first possible inner
boundary site to a common outer box around each moving center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical Finset

variable {a : Spacing} {m M : ℕ} {d : ℤ} {z : Site}

def region (m M : ℕ) := box (3*M) \ box (m-1)
def band (a : Spacing) (z : Site) : ℤ := ⌈Real.log (a.val * ‖z‖)⌉
def radius (a : Spacing) (d : ℤ) := max a.val (Real.exp d)
def offsets (a : Spacing) (m M : ℕ) (d : ℤ) :=
  (region m M).filter fun z => band a z = d
def blocks (a : Spacing) (m M : ℕ) :=
  (region m M).image (band a) ×ˢ (univ : Finset Channel)
def levels (a : Spacing) (m M : ℕ) :=
  (blocks a m M).image pack

theorem region_norm (hz : z ∈ region m M) : 1 ≤ ‖z‖ := by
  have h : z ≠ 0 := by
    intro he
    exact (mem_sdiff.mp hz).2 (mem_box_norm.mpr (by rw [he,norm_zero]; positivity))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  change z i ≠ 0 at hi
  have hu : (1:ℤ) ≤ |z i| := Int.add_one_le_iff.mpr (abs_pos.mpr hi)
  refine le_trans ?_ (norm_le_pi_norm z i)
  rw [Int.norm_eq_abs]
  exact_mod_cast hu

theorem mem_offsets : z ∈ offsets a m M d ↔ z ∈ region m M ∧ band a z = d :=
  mem_filter

theorem offset_bounds (hz : z ∈ offsets a m M d) :
    a.val * ‖z‖ ≤ Real.exp d ∧ Real.exp d < Real.exp 1 * (a.val * ‖z‖) := by
  obtain ⟨hr,rfl⟩ := mem_offsets.mp hz
  have h := mul_pos a.property (zero_lt_one.trans_le (region_norm hr))
  constructor
  · exact (Real.log_le_iff_le_exp h).mp (Int.le_ceil _)
  · have hu := Real.exp_lt_exp.mpr (Int.ceil_lt_add_one (Real.log (a.val * ‖z‖)))
    rw [Real.exp_add, Real.exp_log h, mul_comm _ (Real.exp 1)] at hu
    exact hu

theorem radius_eq (hz : z ∈ offsets a m M d) : radius a d = Real.exp d :=
  max_eq_right ((le_mul_of_one_le_right a.property.le
    (region_norm (mem_offsets.mp hz).1)).trans (offset_bounds hz).1)

theorem inside (a : Spacing) (m M : ℕ) (d : ℤ) :
    offsets a m M d ⊆ box ⌊radius a d / a.val⌋₊ := by
  intro z hz
  rw [radius_eq hz, mem_box_norm]
  have h := (le_div_iff₀' a.property).mpr (offset_bounds hz).1
  apply pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _ ) |>.mpr
  intro i
  have hi := (norm_le_pi_norm z i).trans h
  rw [Int.norm_eq_abs] at hi ⊢
  have hv : ((z i).natAbs:ℝ) ≤ Real.exp d / a.val := by simpa using hi
  exact (show |(z i:ℝ)| = (z i).natAbs by simp).trans_le
    (Nat.cast_le.mpr (Nat.le_floor hv))

theorem shift {k : ℕ} (hk : k ∈ levels a m M) :
    |((unpack k).1:ℝ)| ≤ (k:ℝ) * interval + 1 ∧
    (k:ℝ) * interval ≤ |((unpack k).1:ℝ)| + 1 := by
  obtain ⟨⟨d,c⟩,_,rfl⟩ := mem_image.mp hk
  rw [unpack_pack]
  exact ⟨sub_le_iff_le_add.mp (pack_bounds d c).1,(pack_bounds d c).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
end
