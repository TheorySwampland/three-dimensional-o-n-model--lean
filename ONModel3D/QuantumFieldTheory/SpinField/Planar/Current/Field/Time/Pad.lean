module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Drop.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A uniformly sampled negative leg per separated positive center.
The scale offset depends on the order, while the comparison tolerance
may shrink with the scale. No axial lower bound by the box density is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad

open MeasureTheory NonGaussian
open NonGaussian.Relative (block)
open NonGaussian.Relative.Weak (State)
open Twist.Row.Retain.Weak (Interior)

open NonGaussian.Relative (block_card)
open NonGaussian.Relative.Weak (small small_pos)
open NonGaussian.Threshold
open Critical (slidingConstant slidingConstant_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem scale (hν : IsFreeBoundaryState betaChi ν) (o : Site)
    {j k s : ℕ} (hs : s = j + k) :
    (4096 * ((2:ℝ)^j)^2 * slidingConstant)⁻¹ *
      boxDensity ν (2^s) * (block o s).card ≤ boxSum ν (2^k) / 4096 := by
  have hc := slidingConstant_pos
  have he := boxSum_scale hν (by positivity : 0 < (2:ℕ)^k)
    (Nat.pow_le_pow_right (by decide) (by omega : k ≤ s))
  rw [block_card,boxDensity,Nat.cast_pow,Nat.cast_two,mul_assoc,
    div_mul_cancel₀ _ (by positivity),inv_mul_le_iff₀ (by positivity)]
  refine ((div_le_iff₀ (by positivity)).mp he).trans_eq ?_
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two,hs,pow_add]
  field_simp

/-- Unnormalised sum over the negative endpoints in a dyadic block.
Only a local lower comparison of the two-point functions and the
absolute upper comparison in the same block enter the proof. -/
theorem lower (hν : IsFreeBoundaryState betaChi ν) (m n : ℕ) :
    ∃ c > (0 : ℝ), ∃ j : ℕ, ∀ l : ℕ, j ≤ l →
      ∃ ε > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ ε →
      ∀ {J : State} {o : Site} {X : List Site},
        Interior ν J (block o (n+(l+1))) δ → X.length ≤ m →
        (∀ x ∈ X, x ∈ block o (n+(l+1))) →
        X.Pairwise (fun x y => (2:ℝ)^l ≤ dist x y) →
        Bound J (block o (n+(l+1))) X (c * boxDensity ν (2^(n+(l+1)))) := by
  let w := min 1 (small m)
  have hw : 0 < w / 4 := div_pos (lt_min zero_lt_one (small_pos m)) (by norm_num)
  obtain ⟨D,_,hd⟩ := Qualification.fixed_axial_drop hν (inv_pos.mpr hw)
  obtain ⟨j,hj⟩ : ∃ j : ℕ, D*4+2 ≤ 2^j := ⟨D*4+2,Nat.lt_two_pow_self.le⟩
  have hC := slidingConstant_pos
  refine ⟨(4096 * ((2:ℝ)^(n+j+1))^2 * slidingConstant)⁻¹,by positivity,j,?_⟩
  intro l hl
  let k := l-j
  have hs : n+(l+1) = n+j+1+k := by omega
  have hr : 0 < (4:ℕ)*2^k := by positivity
  have hu := axial_pos hν (4*2^k)
  refine ⟨w / 4 * axial ν (4*2^k),mul_pos hw hu,?_⟩
  intro δ _ hδ J o X hi hm hx ha
  have he : axial ν (D*(4*2^k)) + δ ≤ w * (axial ν (4*2^k) / 2) := by
    linarith only [hδ,(inv_mul_le_iff₀ hw).mp (hd _ hr)]
  have hb : D*(4*2^k) + 2*2^k ≤ 2^l := by
    rw [← Nat.mul_assoc,← Nat.add_mul]
    exact (Nat.mul_le_mul_right _ hj).trans_eq (by rw [← pow_add,show j+k = l by omega])
  have hb' : ((D*(4*2^k) + 2*2^k : ℕ):ℝ) ≤ 2^l := by exact_mod_cast hb
  have hg := boxDensity_pos hν (by positivity : 0 < (2:ℕ)^(n+(l+1)))
  exact of_margin hν hi (by omega : k ≤ n+(l+1)) he hm hx
    (ha.imp (fun h => hb'.trans h)) (by positivity) (scale hν o hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad
