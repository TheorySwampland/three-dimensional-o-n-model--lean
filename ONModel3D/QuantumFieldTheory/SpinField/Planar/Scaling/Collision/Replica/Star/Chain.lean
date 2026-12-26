module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star.Chain.Vertical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain.Comparison

/-! The vertical chain comparison of endpoint/positive.md (2) for two
families of couplings sharing the central layer. Overlapping supports
are allowed. No factor for the number of copies is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)
    (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w)
include hv hw

/-- Maximum over the three possible layers of the starting point. -/
def peak (x : I) (j : Node × I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Node => response (star g v w hv hw) 1 (k,x) j

theorem le_peak (i j : Node × I) :
    response (star g v w hv hw) 1 i j ≤ peak g v w hv hw i.2 j :=
  Finset.le_sup' (fun k => response (star g v w hv hw) 1 (k,i.2) j) (Finset.mem_univ i.1)

/-- Keep the exact target of each vertical edge, including the two
possible exits from the center at a common site. -/
theorem chain_direct (i j : Node × I) :
    response (star g v w hv hw) 1 i j ≤
      (if i.1 = j.1 then response g 1 i.2 j.2 else 0) +
        ∑ x, response g 1 i.2 x * ∑ b, Vertical.rate v w (i.1,x) b *
          response (star g v w hv hw) 1 (Vertical.target (i.1,x) b) j := by
  classical
  have h := Vertical.cut v w hv hw g i j
  simp_rw [response_zero] at h
  refine h.trans_eq (congrArg₂ (· + ·) rfl ?_)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem i.1 (Finset.mem_univ _)]
  · simp only [ite_true]
  · intro k _ hk
    simp only [ite_eq_right (Ne.symm hk),zero_mul,Finset.sum_const_zero]

/-- Each layer sees at most the sum of the two vertical rates. -/
theorem chain (i j : Node × I) :
    response (star g v w hv hw) 1 i j ≤
      (if i.1 = j.1 then response g 1 i.2 j.2 else 0) +
        ∑ x, response g 1 i.2 x *
          (v x * peak g v w hv hw x j + w x * peak g v w hv hw x j) := by
  refine (chain_direct g v w hv hw i j).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun x _ => ?_))
  apply mul_le_mul_of_nonneg_left _ (response_nonneg g _ _ _)
  have hb (b : Bool) : Vertical.rate v w (i.1,x) b *
      response (star g v w hv hw) 1 (Vertical.target (i.1,x) b) j ≤
      (if b then v x else w x) * peak g v w hv hw x j := by
    refine mul_le_mul ?_ (le_peak g v w hv hw _ j) (response_nonneg _ _ _ _)
      (ite_nonneg (hv x) (hw x))
    unfold Vertical.rate
    split
    · exact le_rfl
    · exact ite_nonneg (hv _) (hw _)
  rw [Fintype.sum_bool]
  exact add_le_add (hb true) (hb false)

theorem peak_le (x : I) (j : Node × I) :
    peak g v w hv hw x j ≤ response g 1 x j.2 +
      ∑ y, response g 1 x y * (v y + w y) * peak g v w hv hw y j := by
  refine Finset.sup'_le _ _ fun k _ => (chain g v w hv hw (k,x) j).trans (add_le_add ?_ ?_)
  · split
    · exact le_rfl
    · exact response_nonneg _ _ _ _
  · simp only [mul_assoc, add_mul, le_refl]

/-- Any scalar supersolution controls the response at every layer.
Check the strict weighted row bound only on the support of v+w. -/
theorem chain_le (j : Node × I) {p U : I → ℝ}
    (hp : ∀ x, v x + w x ≠ 0 → 0 < p x)
    (hr : ∀ x, v x + w x ≠ 0 → (∑ y, response g 1 x y * (v y + w y) * p y) < p x)
    (hU : ∀ x, response g 1 x j.2 +
      (∑ y, response g 1 x y * (v y + w y) * U y) ≤ U x)
    (i : Node × I) :
    response (star g v w hv hw) 1 i j ≤ U i.2 := by
  classical
  let S := Finset.univ.filter fun x => v x + w x ≠ 0
  refine (le_peak g v w hv hw i j).trans (Chain.le_supersolution_on (next := fun _ y => y)
    (K := fun x y => response g 1 x y * (v y + w y)) (p := p)
    (D := fun x => peak g v w hv hw x j) (A := fun x => response g 1 x j.2) S
    (fun _ y => mul_nonneg (response_nonneg _ _ _ _) (add_nonneg (hv y) (hw y))) ?_
    (fun x hx => hp x (Finset.mem_filter.mp hx).2)
    (fun x hx => hr x (Finset.mem_filter.mp hx).2)
    (fun x => peak_le g v w hv hw x j) hU i.2)
  intro x y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,right_ne_zero_of_mul hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star
end
