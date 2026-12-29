module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law

/-! Splitting the two disjoint records preserves the total mass and the
law of each side together with the common record. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Law

open Critical (Spacing)
open Finset MeasureTheory UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light (Index Patch)
open Scaling.Equator.Loop.Time.Light.Wave (rest restrictBits)
open Recovery.Plane.Hole.Entropy (conditional factor_eq_div sum_conditional
  sum_single_reference sum_weight_mul_restrict weight_restrict_le)
open scoped Classical

variable {α : Type*} [DecidableEq α] {D X Y : Finset α}
variable (μ : ProbabilityMeasure (α → Bool))

private theorem rest_le (D X Y : Finset α) : D \ (X ∪ Y) ⊆ D \ X :=
  sdiff_subset_sdiff_right D subset_union_left

theorem splitWeight_factor (hX : X ⊆ D) (hY : Y ⊆ D) (hd : Disjoint X Y)
    (w : UniqueCFT.Entropy.Pattern D) :
    splitWeight μ X Y w =
      UniqueCFT.Entropy.weight μ (rest X w) *
        Recovery.Plane.Hole.Entropy.factor μ hX (sdiff_subset : D \ (X ∪ Y) ⊆ D) w := by
  have hZ : X ∪ (D \ (X ∪ Y)) = D \ Y := by
    ext k
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro (h | ⟨h,hn⟩)
      · exact ⟨union_subset hX hY (mem_union_left _ h),fun hk => disjoint_left.mp hd h hk⟩
      · exact ⟨h,fun hk => hn (Or.inr hk)⟩
    · rintro ⟨h,hy⟩
      by_cases hx : k ∈ X
      · exact Or.inl hx
      · exact Or.inr ⟨h,fun hp => hp.elim hx hy⟩
  have hZ' : UniqueCFT.Entropy.weight μ (restrictBits (union_subset hX sdiff_subset :
      X ∪ (D \ (X ∪ Y)) ⊆ D) w) = UniqueCFT.Entropy.weight μ (rest Y w) := by
    have he (A : Finset α) (ha : A ⊆ D) (h : A = D \ Y) :
        UniqueCFT.Entropy.weight μ (restrictBits ha w) = UniqueCFT.Entropy.weight μ (rest Y w) := by
      subst A
      rfl
    exact he _ _ hZ
  by_cases hz : UniqueCFT.Entropy.weight μ (rest (X ∪ Y) w) = 0
  · have hm : UniqueCFT.Entropy.weight μ (rest X w) ≤ UniqueCFT.Entropy.weight μ (rest (X ∪ Y) w) :=
      weight_restrict_le μ (rest_le D X Y) (rest X w)
    have hx : UniqueCFT.Entropy.weight μ (rest X w) = 0 :=
      le_antisymm (hm.trans_eq hz) (weight_nonneg _ _)
    simp only [splitWeight,hx,zero_mul,zero_div]
  · rw [splitWeight,factor_eq_div μ hX sdiff_subset w hz,hZ',mul_div_assoc]
    rfl

theorem sum_splitWeight (hX : X ⊆ D) (hY : Y ⊆ D) (hd : Disjoint X Y) :
    (∑ w : UniqueCFT.Entropy.Pattern D, splitWeight μ X Y w) = 1 := by
  simp_rw [splitWeight_factor μ hX hY hd]
  exact sum_single_reference μ hX (rest_le D X Y)

theorem marginal (hX : X ⊆ D) (hY : Y ⊆ D) (hd : Disjoint X Y)
    (f : UniqueCFT.Entropy.Pattern (D \ X) → ℝ) :
    (∑ w : UniqueCFT.Entropy.Pattern D, splitWeight μ X Y w * f (rest X w)) =
      ∑ w : UniqueCFT.Entropy.Pattern D, UniqueCFT.Entropy.weight μ w * f (rest X w) := by
  have hrest := sum_weight_mul_restrict μ (sdiff_subset : D \ X ⊆ D) f
  change (∑ w : UniqueCFT.Entropy.Pattern D, UniqueCFT.Entropy.weight μ w * f (rest X w)) = _ at hrest
  rw [hrest]
  simp_rw [splitWeight_factor μ hX hY hd]
  have hdis : Disjoint (D \ X) X :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 hb
  let e := split hdis (sdiff_union_of_subset hX)
  have he (a : UniqueCFT.Entropy.Pattern (D \ X)) (x : UniqueCFT.Entropy.Pattern X) :
      rest X (e.symm (a,x)) = a := congrArg Prod.fst (e.apply_symm_apply (a,x))
  have hx (a : UniqueCFT.Entropy.Pattern (D \ X)) (x : UniqueCFT.Entropy.Pattern X) :
      restrictBits hX (e.symm (a,x)) = x := congrArg Prod.snd (e.apply_symm_apply (a,x))
  have hz (a : UniqueCFT.Entropy.Pattern (D \ X)) (x : UniqueCFT.Entropy.Pattern X) :
      rest (X ∪ Y) (e.symm (a,x)) = restrictBits (rest_le D X Y) a :=
    congrArg (restrictBits (rest_le D X Y)) (he a x)
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  let z := restrictBits (rest_le D X Y) a
  calc
    _ = (UniqueCFT.Entropy.weight μ a * f a) * ∑ x : UniqueCFT.Entropy.Pattern X, conditional μ z x := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      change (UniqueCFT.Entropy.weight μ (rest X (e.symm (a,x))) *
        conditional μ (rest (X ∪ Y) (e.symm (a,x))) (restrictBits hX (e.symm (a,x)))) *
        f (rest X (e.symm (a,x))) = (UniqueCFT.Entropy.weight μ a * f a) * conditional μ z x
      rw [he,hz,hx,mul_right_comm]
    _ = _ := by
      let fX : Fintype (UniqueCFT.Entropy.Pattern X) := by
        letI : DecidableEq α := Classical.decEq α
        infer_instance
      have hnorm : (∑ x ∈ @univ (UniqueCFT.Entropy.Pattern X) fX, conditional μ z x) = 1 :=
        sum_conditional μ z X
      calc
        _ = (UniqueCFT.Entropy.weight μ a * f a) *
            ∑ x ∈ @univ (UniqueCFT.Entropy.Pattern X) fX, conditional μ z x := by
          apply congrArg ((UniqueCFT.Entropy.weight μ a * f a) * ·)
          refine sum_congr ?_ fun _ _ => rfl
          ext x
          simp only [mem_univ]
        _ = _ := (congrArg ((UniqueCFT.Entropy.weight μ a * f a) * ·) hnorm).trans (mul_one _)

theorem sum_reference (a : ℕ → Spacing) (X Y : Set ℂ) (p : Index) (hd : Disjoint X Y) :
    (∑ w : Words p, reference a X Y p w) = 1 :=
  sum_splitWeight _ (bits_le a X p) (bits_le a Y p) (bits_disjoint a X Y p hd)

theorem reference_marginal (a : ℕ → Spacing) (X Y : Set ℂ) (p : Index) (hd : Disjoint X Y)
    (f : UniqueCFT.Entropy.Pattern (Patch.total p \ bits a X p) → ℝ) :
    (∑ w : Words p, reference a X Y p w * f (rest (bits a X p) w)) =
      ∑ w : Words p, mass p w * f (rest (bits a X p) w) :=
  marginal _ (bits_le a X p) (bits_le a Y p) (bits_disjoint a X Y p hd) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Law
end
