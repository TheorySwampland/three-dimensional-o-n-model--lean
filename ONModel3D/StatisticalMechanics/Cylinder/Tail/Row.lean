module

public import ONModel3D.StatisticalMechanics.Cylinder.Tail.Kernel
public import ONModel3D.StatisticalMechanics.Cylinder.Tail.Sign
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Majorant

/-! Lift the shortest displacement to an integer triple. A thirty-second
power bound on its covariance suffices for a uniform row sum of eighth
roots. Each displacement occurs once, including at half-period ties. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail

open MeasureTheory
open Direction (north)
open High (Torus)
open Shape (Frequency height majorant majorant_nonneg summable_majorant)
open scoped InnerProductSpace

variable {a b d N : ℕ+} {β h K : ℝ}

private def lift (z : Torus a b d) : Frequency :=
  (z.1.valMinAbs, ![z.2.1.valMinAbs,z.2.2.valMinAbs])

private theorem lift_injective : Function.Injective (lift (a := a) (b := b) (d := d)) := by
  intro z u h
  exact Prod.ext (ZMod.valMinAbs_inj.mp (congrArg Prod.fst h))
    (Prod.ext (ZMod.valMinAbs_inj.mp (congrArg (fun x => x.2 0) h))
      (ZMod.valMinAbs_inj.mp (congrArg (fun x => x.2 1) h)))

private theorem lift_height (z : Torus a b d) : height (lift z) = weight z := by
  have he (j : ℤ) : (j.natAbs:ℝ) = |(j:ℝ)| := by
    rw [← Int.cast_natCast,← Int.abs_eq_natAbs,Int.cast_abs]
  simp only [height,lift,weight,Displacement.separation,Nat.cast_max,he]
  rfl

def row (K : ℝ) := 1 + K * ∑' z, majorant z

theorem row_pos (hK : 1 ≤ K) : 0 < row K :=
  add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (zero_le_one.trans hK) (tsum_nonneg majorant_nonneg))

private theorem sum_le (hK : 1 ≤ K) (x : Torus a b d) :
    (∑ y, K * majorant (lift (y-x))) ≤ row K := by
  have hi : Function.Injective (fun y => lift (y-x)) :=
    fun _ _ h => sub_left_injective (lift_injective h)
  have he := tsum_comp_le_tsum_of_inj summable_majorant majorant_nonneg hi
  rw [tsum_fintype] at he
  rw [← Finset.mul_sum,row]
  exact (mul_le_mul_of_nonneg_left he (zero_le_one.trans hK)).trans
    (le_add_of_nonneg_left zero_le_one)

private theorem eighth {z : Torus a b d} {u : ℝ} (hK : 1 ≤ K)
    (h : weight z ^ 32 * u ≤ K) : u ≤ (K * majorant (lift z)) ^ 8 := by
  have hw := weight_ge z
  have hp := zero_lt_one.trans_le hw
  have h₁ : u ≤ (K / weight z ^ 4)^8 := by
    rw [div_pow,← pow_mul,le_div_iff₀ (by positivity),mul_comm]
    exact h.trans (le_self_pow₀ hK (by decide))
  refine h₁.trans (pow_le_pow_left₀ (div_nonneg (zero_le_one.trans hK) (by positivity)) ?_ 8)
  rw [majorant,lift_height,← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (zero_le_one.trans hK) (Real.one_le_sqrt.mpr hw)) (by positivity)

theorem Decay.conditional (hd : Decay N a b d β h 32 K) (hK : 1 ≤ K) :
    Conditional.Tail (Ghost.law N β (High.box a b d) h)
      (Sign.action β (High.box a b d) h) (row K) := by
  refine ⟨fun x y => K * majorant (lift (y-x)),fun _ _ =>
    mul_nonneg (zero_le_one.trans hK) (majorant_nonneg _),sum_le hK,fun x y => ?_⟩
  simp_rw [corr_eq]
  exact eighth hK (hd (north N) (by rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]; norm_num) x y)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Tail
end
