module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Definition

/-! Across different copies, a vertical jump is necessary. It suffices
to bound the continuation on the support of the first possible vertical
rate, even if the two external sites coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : Graph I E}
    {v w a b : I → ℝ} {hv : 0 ≤ v} {hw : 0 ≤ w} {J : I → I → ℝ} {j : I}

private theorem row (hs : Chain.Scale g (v+w) a b) {r : I → ℝ}
    (hr : 0 ≤ r) (hle : r ≤ v+w) {F : I → ℝ}
    (hF : ∀ k, r k ≠ 0 → F k ≤ a k * b j) (i : I) :
    (∑ k, response g 1 i k * r k * F k) ≤ a i * b j := by
  calc
    _ ≤ (∑ k, response g 1 i k * (v+w) k * a k) * b j := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      have hg := response_nonneg g 1 i k
      have ha := (hs.ha k).le
      have hb := (hs.hb j).le
      rw [mul_assoc _ (a k)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hle k) hg) (mul_nonneg ha hb))
      rcases eq_or_ne (r k) 0 with h|h
      · simp [h]
      exact mul_le_mul_of_nonneg_left (hF k h) (mul_nonneg hg (hr k))
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hs.plus i).trans
      (mul_le_of_le_one_left (hs.ha i).le (by norm_num))) (hs.hb j).le

private theorem pair (hs : Chain.Scale g (v+w) a b) {r : I → ℝ}
    (hr : 0 ≤ r) (hle : r ≤ v+w)
    (hd : ∀ x y, response (double g r hr) 1 x y ≤ J x.2 y.2)
    (hi : ∀ k, r k ≠ 0 → J k j ≤ a k * b j) (i : I) {l l' : Bool} (hne : l ≠ l') :
    response (double g r hr) 1 (l,i) (l',j) ≤ a i * b j := by
  have h := chain g r hr (l,i) (l',j)
  rw [ite_eq_right hne,zero_add] at h
  exact h.trans (row hs hr hle (fun k hk => (hd _ _).trans (hi k hk)) i)

omit [Fintype I] in
private theorem support {k : I} (hk : (v+w) k ≠ 0) : v k ≠ 0 ∨ w k ≠ 0 := by
  by_contra! h
  exact hk (by simp [h])

variable (h : Screen g v w hv hw J) (hs : Chain.Scale g (v+w) a b)
include h hs

theorem cross_both (hi : ∀ k, v k ≠ 0 ∨ w k ≠ 0 → J k j ≤ a k * b j) (i : I)
    {l l' : Bool} (hne : l ≠ l') :
    response (double g (v+w) (add_nonneg hv hw)) 1 (l,i) (l',j) ≤ a i * b j :=
  pair hs (add_nonneg hv hw) le_rfl h.both (fun k hk => hi k (support hk)) i hne

theorem cross_rest (hi : ∀ k, v k ≠ 0 → J k j ≤ a k * b j) (i : I)
    {l l' : Bool} (hne : l ≠ l') :
    response (double g v hv) 1 (l,i) (l',j) ≤ a i * b j :=
  pair hs hv (le_add_of_nonneg_right hw) h.rest hi i hne

theorem cross_single (hi : ∀ k, w k ≠ 0 → J k j ≤ a k * b j) (i : I)
    {l l' : Bool} (hne : l ≠ l') :
    response (double g w hw) 1 (l,i) (l',j) ≤ a i * b j :=
  pair hs hw (le_add_of_nonneg_left hv) h.single hi i hne

theorem cross_triple (hi : ∀ k, v k ≠ 0 ∨ w k ≠ 0 → J k j ≤ a k * b j) (i : I)
    {l l' : Star.Node} (hne : l ≠ l') :
    response (Star.star g v w hv hw) 1 (l,i) (l',j) ≤ a i * b j := by
  have ht := Star.chain g v w hv hw (l,i) (l',j)
  rw [ite_eq_right hne,zero_add] at ht
  simp only [← add_mul,← mul_assoc] at ht
  refine ht.trans (row hs (add_nonneg hv hw) le_rfl (fun k hk => ?_) i)
  exact Finset.sup'_le _ _ fun z _ => (h.triple (z,k) (l',j)).trans (hi k (support hk))

/-- The true leaf first returns to the center with rate v. -/
theorem cross_true (hi : ∀ k, v k ≠ 0 → J k j ≤ a k * b j) (i : I)
    {l' : Star.Node} (hne : some true ≠ l') :
    response (Star.star g v w hv hw) 1 (some true,i) (l',j) ≤ a i * b j := by
  have ht := Star.chain_direct g v w hv hw (some true,i) (l',j)
  simp [-response_one,hne,Star.Vertical.rate,Star.Vertical.target,← mul_assoc] at ht
  exact ht.trans (row hs hv (le_add_of_nonneg_right hw)
    (fun k hk => (h.triple (none,k) (l',j)).trans (hi k hk)) i)

/-- The false leaf first returns to the center with rate w. -/
theorem cross_false (hi : ∀ k, w k ≠ 0 → J k j ≤ a k * b j) (i : I)
    {l' : Star.Node} (hne : some false ≠ l') :
    response (Star.star g v w hv hw) 1 (some false,i) (l',j) ≤ a i * b j := by
  have ht := Star.chain_direct g v w hv hw (some false,i) (l',j)
  simp [-response_one,hne,Star.Vertical.rate,Star.Vertical.target,← mul_assoc] at ht
  exact ht.trans (row hs hw (le_add_of_nonneg_left hv)
    (fun k hk => (h.triple (none,k) (l',j)).trans (hi k hk)) i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen
