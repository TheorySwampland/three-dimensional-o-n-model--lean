module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Partition
public import UniqueCFT.Geometry.Sector.Level.Mesh
public import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform scalar grid with two unbounded end cells, applied
separately to the Gaussian coordinates. Each cell has a nonempty
open interior and hence positive Gaussian probability at every
signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize.Grid

open MeasureTheory UniqueCFT.Geometry.Sector.Level.Mesh

variable {m : ℕ} {I : Type} [Fintype I]

def index (m : ℕ) (x : ℝ) := clamp m ⌊x*m⌋

theorem measurable_index (m : ℕ) : Measurable (index m) :=
  (measurable_of_countable (clamp m)).comp
    (Int.measurable_floor.comp (measurable_id.mul_const (m : ℝ)))

theorem mem_cell (hm : 0 < m) (x : ℝ) : x ∈ cell (index m x) := by
  let j := ⌊x*m⌋
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine ⟨or_iff_not_imp_left.mpr ?_,or_iff_not_imp_left.mpr ?_⟩
  · intro h
    exact (div_le_iff₀ hp).mpr ((Int.cast_le.mpr (clamp_lower m j h)).trans (Int.floor_le _))
  intro h
  exact (le_div_iff₀ hp).mpr ((Int.lt_floor_add_one (x*m)).le.trans
    (add_le_add (Int.cast_le.mpr (clamp_upper m j h)) le_rfl))

theorem interior (hm : 0 < m) (i : Index m) :
    Set.Ioo (left i) (right i) ⊆ index m ⁻¹' {i} := by
  intro x hx
  exact (unique hm (show x ∈ zone i from ⟨.inr hx.1,.inr hx.2⟩) (mem_cell hm x)).symm

private theorem middle {R x : ℝ} (hm : 0 < m) (hM : R + 1 < (m : ℝ)) (hx : |x| ≤ R) :
    (index m x).val ≠ lo m ∧ (index m x).val ≠ hi m := by
  have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hl : lo m < hi m := by
    unfold lo hi
    have hm' : 0 < (m : ℤ) := by exact_mod_cast hm
    exact neg_lt_self (by positivity)
  obtain ⟨hxl,hxr⟩ := mem_cell hm x
  constructor
  · intro h
    have hq := hxr.resolve_left (h.trans_lt hl).ne
    unfold right at hq
    rw [h,lo,le_div_iff₀ hp] at hq
    push_cast at hq
    nlinarith only [hq,h₁,mul_lt_mul_of_pos_right hM hp,
      mul_le_mul_of_nonneg_right (abs_le.mp hx).1 hp.le]
  intro h
  have hq := hxl.resolve_left (hl.trans_eq h.symm).ne'
  unfold left at hq
  rw [h,hi,div_le_iff₀ hp] at hq
  push_cast at hq
  nlinarith only [hq,hp,mul_lt_mul_of_pos_right hM hp,
    mul_le_mul_of_nonneg_right (abs_le.mp hx).2 hp.le]

theorem close {R x y : ℝ} (hm : 0 < m) (hM : R + 1 < (m : ℝ)) (hx : |x| ≤ R)
    (hxy : index m y = index m x) : |y-x| ≤ (m : ℝ)⁻¹ := by
  obtain ⟨hl,hr⟩ := middle hm hM hx
  obtain ⟨hxl,hxr⟩ := mem_cell hm x
  have hy := mem_cell hm y
  rw [hxy] at hy
  rw [← width (index m x)]
  exact abs_sub_le_iff.mpr ⟨sub_le_sub (hy.2.resolve_left hr) (hxl.resolve_left hl),
    sub_le_sub (hxr.resolve_left hr) (hy.1.resolve_left hl)⟩

def read (m : ℕ) (x : I → ℝ) := index m ∘ x

omit [Fintype I] in
theorem measurable_read (m : ℕ) : Measurable (read (I := I) m) :=
  Measurable.of_eval fun i => (measurable_index m).comp (measurable_pi_apply i)

theorem volume_pos (hm : 0 < m) (a : I → Index m) :
    0 < volume (read m ⁻¹' {a}) := by
  let U := Set.univ.pi (fun i => Set.Ioo (left (a i)) (right (a i)))
  have ho : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hn : U.Nonempty := Set.univ_pi_nonempty_iff.mpr fun i => Set.nonempty_Ioo.mpr (sides hm (a i))
  refine (ho.measure_pos volume hn).trans_le (measure_mono fun x hx => ?_)
  exact funext fun i => interior hm (a i) (hx i (Set.mem_univ _))

theorem dist_le {R : ℝ} (hm : 0 < m) (hM : R + 1 < (m : ℝ))
    {x y : I → ℝ} (hx : ‖x‖ ≤ R) (hxy : read m y = read m x) :
    dist y x ≤ (m : ℝ)⁻¹ := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (m : ℝ)⁻¹)).mpr fun i => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact close hm hM ((Real.norm_eq_abs _).ge.trans ((norm_le_pi_norm x i).trans hx))
    (congrFun hxy i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize.Grid
end
