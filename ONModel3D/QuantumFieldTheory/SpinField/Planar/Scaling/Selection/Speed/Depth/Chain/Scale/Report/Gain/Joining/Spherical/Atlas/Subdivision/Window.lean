module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Subdivision.Index
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Many midpoint offsets are arbitrarily small, with
a positive fraction uniform in the subdivision ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Filter Finset Real
open scoped Topology Classical

variable {n b : ℕ}

namespace Cell

def slide {k : ℕ} (h : b / 2 + k ≤ b) (i : Digit k) : Digit b :=
  fun j => ⟨b / 2 + (i j).val,by have := (i j).isLt; omega⟩

theorem slide_injective {k : ℕ} (h : b / 2 + k ≤ b) : Function.Injective (slide h) := by
  intro i j he
  funext t
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (congrFun he t)))

theorem slide_close {a : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : b / 2 + ⌊a*b⌋₊ ≤ b) (i : Digit ⌊a*b⌋₊) (t : Fin 3) :
    |offset (slide h i t)| ≤ a := by
  have hh : ((b/2:ℕ) : ℝ)*2 ≤ b := by exact_mod_cast (show b/2 * 2 ≤ b by omega)
  have hh' : (b:ℝ) ≤ ((b/2:ℕ):ℝ)*2+1 := by exact_mod_cast (show b ≤ b/2 * 2 + 1 by omega)
  have hl : 0 ≤ ((i t).val : ℝ) := Nat.cast_nonneg _
  have hu : ((i t).val:ℝ)+1 ≤ a*b :=
    le_trans (by exact_mod_cast (i t).isLt : ((i t).val:ℝ)+1 ≤ (⌊a*b⌋₊:ℝ))
      (Nat.floor_le (by positivity))
  rw [offset,abs_le]
  change -a ≤ (((b/2 + (i t).val : ℕ) : ℝ) + 1/2) / b - 1/2 ∧
    (((b/2 + (i t).val : ℕ) : ℝ) + 1/2) / b - 1/2 ≤ a
  rw [Nat.cast_add]
  constructor <;> field_simp <;> linarith only [hh,hh',hl,hu,mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) b)]

theorem offsets {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4) :
    ∀ᶠ b : ℕ in atTop, ∃ S : Finset (Digit b), S.Nonempty ∧
      (a/2)^3*b^3 ≤ (S.card:ℝ) ∧ ∀ i ∈ S, ∀ j, |offset (i j)| ≤ a := by
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2/a))] with b hb hb'
  have hb'' : 2 ≤ a*b := by rw [mul_comm]; exact (div_le_iff₀ ha).mp hb'
  have hk : (⌊a*b⌋₊:ℝ) ≤ b/4 :=
    (Nat.floor_le (by positivity)).trans (by linarith only [mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) b)])
  have hk' : ⌊a*b⌋₊ * 4 ≤ b := by exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mp hk
  have h : b / 2 + ⌊a*b⌋₊ ≤ b := by omega
  have hc : a/2*b ≤ (⌊a*b⌋₊:ℝ) := by linarith only [hb'',Nat.lt_floor_add_one (a*b)]
  let S := univ.image (slide h)
  have hs : (a/2)^3*b^3 ≤ (S.card:ℝ) := by
    unfold S
    rw [← mul_pow,card_image_of_injective _ (slide_injective h)]
    simp only [card_univ,Digit,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) hc _
  refine ⟨S,card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hs)),hs,?_⟩
  intro i hi j
  obtain ⟨k,_,rfl⟩ := mem_image.mp hi
  exact slide_close ha hb h k j

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
