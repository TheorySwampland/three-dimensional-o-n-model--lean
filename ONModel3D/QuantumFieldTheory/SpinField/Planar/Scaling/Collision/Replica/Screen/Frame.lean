module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.External

/-! The short-edge estimates of endpoint/positive.md (2). Cutting at
the first vertical jump keeps the direct same-layer pairing with
coefficient one, even when the two new sites coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain.Scale

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : Graph I E}
    {v a b : I → ℝ} {S : I → I → Prop} {P N : List (Bool × I)}
    (h : Scale g v a b) (hv : 0 ≤ v) (hd : Separated g v a b S)
include h hv hd

theorem response_separated (i j : Bool × I) (hij : S i.2 j.2) :
    response (double g v hv) 1 i j ≤ a i.2 * b j.2 := by
  obtain ⟨J,hJ⟩ := exists_screen g v 0 hv le_rfl
  have h₀ : Bound g v J := by simpa only [add_zero] using hJ.toBound
  exact (hJ.rest i j).trans (h₀.separated hv h hd hij)

/-- The part containing at least one vertical step uses only the
separation of the target from the support of the vertical dose. -/
theorem response_tail (i j : Bool × I) (hj : ∀ k, v k ≠ 0 → S k j.2) :
    response (double g v hv) 1 i j ≤
      (if i.1 = j.1 then response g 1 i.2 j.2 else 0) + a i.2 * b j.2 := by
  refine (Replica.chain g v hv i j).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ (∑ k, response g 1 i.2 k * v k * a k) * b j.2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rcases eq_or_ne (v k) 0 with hk|hk
      · rw [hk,mul_zero,zero_mul,zero_mul,zero_mul]
      rw [mul_assoc _ (a k)]
      exact mul_le_mul_of_nonneg_left (h.response_separated hv hd (!i.1,k) j (hj k hk))
        (mul_nonneg (response_nonneg _ _ _ _) (hv k))
    _ ≤ _ := mul_le_mul_of_nonneg_right ((h.plus i.2).trans
      (mul_le_of_le_one_left (h.ha i.2).le (by norm_num))) (h.hb j.2).le

/-- At opposite external charges on different layers the direct
pairing vanishes. No separation between their sites is required. -/
theorem allowed (he : Allowed v S P N) (i : Bool × I) (hi : i ∈ P)
    (j : Bool × I) (hj : j ∈ N) :
    response (double g v hv) 1 i j ≤ a i.2 * b j.2 := by
  rcases eq_or_ne i.1 j.1 with heq|hne
  · exact h.response_separated hv hd i j (he.plain i hi j hj heq)
  simpa only [ite_eq_right hne,zero_add] using h.response_tail hv hd i j (he.target j hj)

/-- Uniform comparison for the old insertions and an additional probe
region. The bare edge is charged only when both probes are in one copy. -/
theorem frame (he : Allowed v S P N) {A : Set I} {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ i ∈ A, a i ≤ r) (hb : ∀ i ∈ A, b i ≤ r)
    (hx : ∀ i ∈ A, ∀ j, v j ≠ 0 → S j i)
    (hp : ∀ x ∈ P, ∀ i ∈ A, S x.2 i) (hn : ∀ i ∈ A, ∀ y ∈ N, S i y.2) :
    Probe.Frame g v hv a b r P N A where
  ha i := (h.ha i).le
  hb i := (h.hb i).le
  hr := hr
  old := h.allowed hv hd he
  source i hi j hj := (h.response_separated hv hd i j (hp i hi j.2 hj)).trans
    (mul_le_mul_of_nonneg_left (hb _ hj) (h.ha _).le)
  target i hi j hj := (h.response_separated hv hd i j (hn i.2 hi j hj)).trans
    (mul_le_mul_of_nonneg_right (ha _ hi) (h.hb _).le)
  pair i j hi hj := (h.response_tail hv hd i j (hx j.2 hj)).trans (add_le_add le_rfl
    ((mul_le_mul (ha _ hi) (hb _ hj) (h.hb _).le hr).trans_eq (sq _).symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain.Scale
