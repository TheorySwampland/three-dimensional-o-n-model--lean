module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Basic.Value

/-! Deleting occurrences preserves the constraints on the surviving
labels. Reversing the two charges or exchanging sheets transposes the
exceptional pair factor, so both its row and column bounds are needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge

variable {I E : Type} {p n s t : I → ℕ}

theorem support {p' : I → ℕ} {i : I} (hp : p' ≤ p) (hi : p' i ≠ 0) : p i ≠ 0 :=
  (lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (hp i)).ne'

theorem support_add {p q : I → ℕ} {i : I} (hi : (p + q : I → ℕ) i ≠ 0) :
    p i ≠ 0 ∨ q i ≠ 0 := by
  by_contra! h
  exact hi (by simp [h.1, h.2])

theorem support_single [DecidableEq I] {i j : I} (hi : (p + Pi.single j 1 : I → ℕ) i ≠ 0) :
    p i ≠ 0 ∨ i = j :=
  (support_add hi).imp_right fun h => by_contra fun hn => h (Pi.single_eq_of_ne hn _)

theorem support_sheets {i : Bool × I} (hi : sheets p t i ≠ 0) :
    p i.2 ≠ 0 ∨ t i.2 ≠ 0 := by
  rcases i with ⟨(_|_), i⟩
  · exact .inr hi
  · exact .inl hi

theorem support_layers {i : Star.Node × I} (hi : Star.layers p t 0 i ≠ 0) :
    p i.2 ≠ 0 ∨ t i.2 ≠ 0 := by
  rcases i with ⟨(_|(_|_)), i⟩
  · exact .inl hi
  · exact (hi rfl).elim
  · exact .inr hi

variable [Fintype I] {R : Units I} {v w : I → ℝ} {u L : ℝ} {d : ℕ}

theorem total_mono {p' : I → ℕ} (hp : p' ≤ p) : Group.total p' ≤ Group.total p :=
  Finset.sum_le_sum fun i _ => hp i

theorem Units.Fits.reduce (hf : R.Fits v w d p n s t)
    {p' n' : I → ℕ} (hp : p' ≤ p) (hn : n' ≤ n) :
    R.Fits v w d p' n' s t where
  pos := (Nat.add_le_add_right (total_mono hp) _).trans hf.pos
  neg := (Nat.add_le_add_right (total_mono hn) _).trans hf.neg
  plain i j h := hf.plain i j (h.imp_left fun e => ⟨support hp e.1, support hn e.2⟩)
  source i j hi hj := hf.source i j (hi.imp_left (support hp)) hj
  target i j hi hj := hf.target i j hi (hj.imp_left (support hn))

theorem Units.Fits.swap (hf : R.Fits v w d p n s t) :
    R.swap.Fits v w d n p t s where
  pos := hf.neg
  neg := hf.pos
  plain i j h := hf.plain j i (h.imp And.symm And.symm)
  source i j hi hj := hf.target j i hj hi
  target i j hi hj := hf.source j i hj hi

theorem Units.Fits.exchange (hf : R.Fits v w d p n s t) :
    R.swap.Fits v w d s t p n where
  pos := by rw [add_comm]; exact hf.neg
  neg := by rw [add_comm]; exact hf.pos
  plain i j h := hf.plain j i (h.symm.imp And.symm And.symm)
  source i j hi hj := hf.target j i hj hi.symm
  target i j hi hj := hf.source j i hj.symm hi

theorem Units.Fits.clean (hf : R.Fits v w d p n s t) {i j : I}
    (hx : p i ≠ 0 ∨ t i ≠ 0) (hy : n j ≠ 0 ∨ s j ≠ 0) : R.Clean v w i j :=
  fun k hk => ⟨hf.source i k hx hk, hf.target k j hk hy⟩

theorem Units.Fits.plain_sheets (hf : R.Fits v w d p n s t) {x y : Bool × I}
    (hx : sheets p t x ≠ 0) (hy : sheets n s y ≠ 0) (he : x.1 = y.1) :
    R.H x.2 y.2 = 1 := by
  rcases x with ⟨a, i⟩
  rcases y with ⟨b, j⟩
  change a = b at he
  subst b
  cases a
  · exact hf.plain i j (.inr ⟨hx, hy⟩)
  · exact hf.plain i j (.inl ⟨hx, hy⟩)

theorem Units.Fits.plain_layers (hf : R.Fits v w d p n s t) {x y : Star.Node × I}
    (hx : Star.layers p t 0 x ≠ 0) (hy : Star.layers n s 0 y ≠ 0) (he : x.1 = y.1) :
    R.H x.2 y.2 = 1 := by
  rcases x with ⟨a, i⟩
  rcases y with ⟨b, j⟩
  change a = b at he
  subst b
  rcases a with (_|(_|_))
  · exact hf.plain i j (.inl ⟨hx, hy⟩)
  · exact (hx rfl).elim
  · exact hf.plain i j (.inr ⟨hx, hy⟩)

theorem Units.Rows.swap (hr : R.Rows v u) : R.swap.Rows v u where
  total := by simp only [rate_swap]; exact hr.total
  right i hi := by simp only [rate_swap]; exact hr.left i hi
  left i hi := by simp only [rate_swap]; exact hr.right i hi

theorem Units.Rows.nonneg (hr : R.Rows v u) (hv : 0 ≤ v) : 0 ≤ u :=
  (Finset.sum_nonneg fun i _ => R.rate_nonneg hv i).trans hr.total

theorem Units.Rows.sum_le (hr : R.Rows v u) (hv : 0 ≤ v) :
    (∑ i, ∑ j, R.rate v i * R.rate v j * R.H i j) ≤ u ^ 2 := by
  calc
    _ ≤ ∑ i, R.rate v i * u := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : v i = 0
      · simp [Units.rate, hi]
      simp only [mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hr.right i hi) (R.rate_nonneg hv i)
    _ ≤ _ := by
      rw [← Finset.sum_mul, sq]
      exact mul_le_mul_of_nonneg_right hr.total (hr.nonneg hv)

variable [Fintype E] {g : Graph I E} {hv : 0 ≤ v} {hw : 0 ≤ w}

theorem Control.swap (h : Control g v w hv hw R L u) :
    Control g v w hv hw R.swap L u where
  outer := h.outer.swap
  inner := h.inner.swap
  apart i j hi hj := h.reverse j i hj hi
  reverse i j hi hj := h.apart j i hj hi
  base i j := by
    rw [response_comm]
    exact (h.base j i).trans_eq (by rw [mul_comm (R.a j)]; rfl)
  both i j := by
    rw [response_comm]
    exact (h.both j i).trans_eq (by rw [mul_comm (R.a j.2)]; rfl)
  triple i j := by
    rw [response_comm]
    exact (h.triple j i).trans_eq (by rw [mul_comm (R.a j.2)]; rfl)
  single i j := by
    rw [response_comm]
    exact (h.single j i).trans_eq (by rw [mul_comm (R.a j.2)]; rfl)
  rest i j := by
    rw [response_comm]
    exact (h.rest j i).trans_eq (by rw [mul_comm (R.a j.2)]; rfl)
  cross i j hi hj := by
    rw [response_comm]
    exact (h.back j i hj hi).trans_eq (mul_comm _ _)
  back i j hi hj := by
    rw [response_comm]
    exact (h.cross j i hj hi).trans_eq (mul_comm _ _)
  leaf i hi := (h.leaf i hi).trans_eq (mul_comm _ _)
  sibling i j hi hj := by
    rw [response_comm]
    exact (h.sibling_rev i j hi hj).trans_eq (mul_comm _ _)
  sibling_rev i j hi hj := by
    rw [response_comm]
    exact (h.sibling i j hi hj).trans_eq (mul_comm _ _)
  between i j he hc := by
    rw [response_comm]
    exact (h.between j i he.symm (fun k hk => (hc k hk).symm)).trans_eq (mul_comm _ _)
  between_rest i j he hc := by
    rw [response_comm]
    exact (h.between_rest j i he.symm (fun k hk => (hc k hk).symm)).trans_eq (mul_comm _ _)
  between_star i j he hc := by
    rw [response_comm]
    exact (h.between_star j i he.symm (fun k hk => (hc k hk).symm)).trans_eq (mul_comm _ _)

/-- Only pairs within the same sheet need the ordinary exceptional factor.
For distinct sheets, use the first vertical jump from the external pair. -/
theorem Control.at_both (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    {x y : Bool × I} (hx : sheets p t x ≠ 0) (hy : sheets n s y ≠ 0) :
    response (double g (v+w) (add_nonneg hv hw)) 1 x y ≤ R.a x.2 * R.b y.2 := by
  by_cases he : x.1 = y.1
  · exact (h.both x y).trans_eq (by rw [hf.plain_sheets hx hy he, mul_one])
  · exact h.between x y he (hf.clean (support_sheets hx) (support_sheets hy))

theorem Control.at_rest (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    {x y : Bool × I} (hx : sheets p t x ≠ 0) (hy : sheets n s y ≠ 0) :
    response (double g v hv) 1 x y ≤ R.a x.2 * R.b y.2 := by
  by_cases he : x.1 = y.1
  · exact (h.rest x y).trans_eq (by rw [hf.plain_sheets hx hy he, mul_one])
  · exact h.between_rest x y he (hf.clean (support_sheets hx) (support_sheets hy))

theorem Control.at_triple (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    {x y : Star.Node × I} (hx : Star.layers p t 0 x ≠ 0) (hy : Star.layers n s 0 y ≠ 0) :
    response (Star.star g v w hv hw) 1 x y ≤ R.a x.2 * R.b y.2 := by
  by_cases he : x.1 = y.1
  · exact (h.triple x y).trans_eq (by rw [hf.plain_layers hx hy he, mul_one])
  · exact h.between_star x y he (hf.clean (support_layers hx) (support_layers hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
