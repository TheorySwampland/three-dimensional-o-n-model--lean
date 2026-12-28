module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment.Select
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Mass.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Interval

/-! Leave fixed margins at both ends and omit the first few
retention factors. Their cost is bounded even if the list is
shorter than the number to be omitted. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment

open NonGaussian Budget
open IntegerCharge.Growth.History (count sum_count)

variable {x : ℕ → ℝ} {C α τ A : ℝ} {m n a k k₀ J I : ℕ} {E : Set ℕ}
    {L : List Budget.Segment}

theorem drop_cost (hg : Growth x C) (hτ : 0 ≤ τ)
    (hL : Admissible x α k₀ k J n L) (I : ℕ) :
    totalCost x 0 τ L ≤ totalCost x 0 τ (L.drop I) + I * ((k:ℝ)+C/2) := by
  have hC := hg.nonneg
  have he : (L.length:ℝ) - (L.drop I).length ≤ I := by
    rw [List.length_drop,sub_le_iff_le_add]
    exact_mod_cast (show L.length ≤ I + (L.length-I) by omega)
  have ht := hL.cost_sublist hg le_rfl hτ (List.drop_sublist I L)
  rw [add_zero] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by positivity)))

theorem padded (hg : Growth x C) (hα : 0 < α) (hτ : 0 ≤ τ) (hk : 0 < k)
    (hpay : C/2 + A ≤ (α-τ)*k) (hm : IsRecord x (1+α) m)
    (ha : 1 ≤ a) (hmn : m+a ≤ n) (P : ℕ → Prop) (k₀ J I : ℕ) :
    ∃ L : List Budget.Segment, Admissible x α k₀ k J (n-a) L ∧
      (∀ s ∈ L, s.long = true ∧ m+a ≤ s.u ∧ P s.v) ∧
      x n - x m - ((n:ℝ)-m) + A * L.length - totalCost x 0 τ (L.drop I) ≤
        α * ((n:ℝ)-m) + (2+C) * (2*a+k+
          (count {v | IsRecord x (1+α) v ∧ ¬ P v} m n:ℝ)) + I * ((k:ℝ)+C/2) := by
  let E := {v | IsRecord x (1+α) v ∧ ¬ P v}
  obtain ⟨L,hL,hp,h⟩ := select hg hα hk hpay hm (by omega : m ≤ n-a) E a k₀ J
  refine ⟨L,hL,?_,?_⟩
  · intro s hs
    obtain ⟨he,hu,hv⟩ := hp s hs
    have hr := hL.valid _ hs
    rw [Budget.Segment.Valid,ite_eq_left he] at hr
    exact ⟨he,hu,Classical.byContradiction fun h => hv ⟨hr.2,h⟩⟩
  have hC := hg.nonneg
  have hc : (count E m (n-a+1):ℝ) ≤ count E m n :=
    Nat.cast_le.mpr (count_inside E le_rfl (by omega))
  have he := hg.linear (Nat.sub_le n a)
  rw [Nat.cast_sub (by omega : a ≤ n)] at h he
  have hu := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2+C by positivity)
  linarith only [h,he,hu,drop_cost hg hτ hL I,Nat.cast_nonneg (α := ℝ) a,
    mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) a)]

open MeasureTheory
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem factor (hν : IsFreeBoundaryState betaChi ν) (τ : ℝ)
    {s : Budget.Segment} (hs : s.u+k = s.v) (he : s.long = true) :
    Long.cost ν τ k s = (2:ℝ)^(-s.cost (dyadicLog (boxSum ν)) 0 τ) := by
  have hp := Threshold.boxSum_pos hν
  rw [Long.cost_eq ν τ hs]
  apply Real.logb_injOn_pos one_lt_two
  · exact mul_pos (by positivity) (Long.rootMass_pos hp _ _)
  · exact Real.rpow_pos_of_pos two_pos _
  rw [Real.logb_mul (by positivity) (Long.rootMass_pos hp _ _).ne',
    Real.logb_rpow two_pos (by norm_num), Long.logb_rootMass hp,
    Real.logb_rpow two_pos (by norm_num),Budget.Segment.cost,ite_eq_left he,
    show s.v-k = s.u by omega,← hs,Nat.cast_add]
  ring

theorem product (hν : IsFreeBoundaryState betaChi ν)
    (hL : Admissible (dyadicLog (boxSum ν)) α k₀ k J n L)
    (he : ∀ s ∈ L, s.long = true) (τ : ℝ) :
    (L.map (Long.cost ν τ k)).prod = (2:ℝ)^(-totalCost (dyadicLog (boxSum ν)) 0 τ L) := by
  induction L generalizing n with
  | nil => simp [totalCost]
  | cons s L ih =>
    have hx := he s List.mem_cons_self
    have hs := hL.valid s List.mem_cons_self
    rw [Budget.Segment.Valid,ite_eq_left hx] at hs
    rw [List.map_cons,List.prod_cons,factor hν τ hs.1 hx,
      ih hL.tail (fun t ht => he t (.tail _ ht)),totalCost_cons,neg_add,Real.rpow_add two_pos]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment
