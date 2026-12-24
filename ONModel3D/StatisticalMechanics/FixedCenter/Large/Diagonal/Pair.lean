module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Derivative

/-! Products of two Fourier integrals with one unit of charge at a site. Their
derivatives in the radii are nonnegative combinations of products of the same
kind and one term which cancels for squares of sums,
uniform-phase-diagram/arm/diagonal.md, (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function

variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ}

/-- The derivative in one radius, times the radius, with charges moved one way. -/
theorem slope_eq (hB : Coupling B) (r : V → ℤ) (R : V → ℝ) (x : V) (s : ℝ) :
    s * (∑ y, B x y * R y * (1 / 2 * (value B (r + hop x y) (update R x s) +
        value B (r + hop y x) (update R x s)))) =
      r x * value B r (update R x s) +
        s * ∑ y, B x y * (update R x s y * value B (r + hop y x) (update R x s)) ∧
    s * (∑ y, B x y * R y * (1 / 2 * (value B (r + hop x y) (update R x s) +
        value B (r + hop y x) (update R x s)))) =
      -r x * value B r (update R x s) +
        s * ∑ y, B x y * (update R x s y * value B (r + hop x y) (update R x s)) := by
  let Q := update R x s
  have hQ (y : V) : B x y * R y = B x y * Q y := by
    by_cases h : y = x
    · subst h
      rw [hB.loop, zero_mul, zero_mul]
    · rw [show Q y = R y from update_of_ne h _ _]
  have h := charge_value hB r Q x
  rw [show Q x = s from update_self _ _ _] at h
  simp only [hQ]
  constructor
  · rw [h, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by ring
  · rw [neg_mul, h, ← mul_neg, ← mul_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by ring

variable (B) (g : V)

/-- One unit of charge moved from `x` to `g` in the first of two copies. -/
def cross (x : V) (a b r : V → ℤ) (R : V → ℝ) : ℝ :=
  value B (r + hop x g + a) R * value B (r + b) R

/-- The symmetric product with the radius at the site. -/
def flow (a b : V → ℤ) (x : V) (r : V → ℤ) (R : V → ℝ) : ℝ :=
  (if x = g then 1 else R x) * (1 / 2 * (cross B g x a b r R + cross B g x b a r R))

/-- The value at `g` is multiplied by the radius at `g`, the others are unchanged. -/
def lifted (u : V → (V → ℤ) → (V → ℝ) → ℝ) (y : V) (r : V → ℤ) (R : V → ℝ) : ℝ :=
  if y = g then R g * u g r R else u y r R

variable {B g}

theorem lifted_flow (a b : V → ℤ) (y : V) (r : V → ℤ) (R : V → ℝ) :
    lifted g (flow B g a b) y r R =
      R y * (1 / 2 * (cross B g y a b r R + cross B g y b a r R)) := by
  by_cases h : y = g
  · subst h
    simp [lifted, flow]
  · simp [lifted, flow, h]

theorem cross_shift (x y : V) (a b r : V → ℤ) (R : V → ℝ) :
    value B (r + hop x g + a + hop y x) R * value B (r + b) R = cross B g y a b r R ∧
      value B (r + hop x g + a) R * value B (r + b + hop x y) R =
        cross B g y a b (r + hop x y) R := by
  have h1 : r + hop x g + a + hop y x = r + hop y g + a := by
    rw [← hop_add y x g]
    abel
  have h2 : r + hop x y + hop y g + a = r + hop x g + a := by
    rw [← hop_add x y g]
    abel
  have h3 : r + b + hop x y = r + hop x y + b := by abel
  unfold cross
  rw [h1, h2, h3]
  exact ⟨rfl, rfl⟩

/-- The derivative of a product with one charge at the varying site, times the radius. -/
theorem hasDerivAt_cross (hB : Coupling B) {x : V} (hx : x ≠ g) (a b r : V → ℤ) (R : V → ℝ)
    (s : ℝ) : ∃ D, HasDerivAt (fun t => cross B g x a b r (update R x t)) D s ∧
      s * D = (-1 + a x - b x) * cross B g x a b r (update R x s) +
        s * ∑ y, B x y * (update R x s y * (cross B g y a b r (update R x s) +
          cross B g y a b (r + hop x y) (update R x s))) := by
  let Q := update R x s
  refine ⟨_, (hasDerivAt_value hB (r + hop x g + a) R x s).mul
    (hasDerivAt_value hB (r + b) R x s), ?_⟩
  have h1 := (slope_eq hB (r + hop x g + a) R x s).1
  have h2 := (slope_eq hB (r + b) R x s).2
  have h3 : ((r + hop x g + a) x : ℝ) - (r + b) x = -1 + a x - b x := by
    simp only [hop, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hx]
    push_cast
    ring
  have h4 : ∑ y, B x y * (Q y * (cross B g y a b r Q + cross B g y a b (r + hop x y) Q)) =
      (∑ y, B x y * (Q y * value B (r + hop x g + a + hop y x) Q)) * value B (r + b) Q +
        value B (r + hop x g + a) Q * ∑ y, B x y * (Q y * value B (r + b + hop x y) Q) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← (cross_shift x y a b r Q).1, ← (cross_shift x y a b r Q).2]
    ring
  rw [h4, ← h3, cross]
  linear_combination value B (r + b) Q * h1 + value B (r + hop x g + a) Q * h2

/-- The equation at a site other than `g`, up to the antisymmetric term. -/
theorem hasDerivAt_flow (hB : Coupling B) {x : V} (hx : x ≠ g) (a b r : V → ℤ) (R : V → ℝ)
    (s : ℝ) : HasDerivAt (fun t => flow B g a b x r (update R x t))
      (s * (∑ y, B x y * (lifted g (flow B g a b) y r (update R x s) +
        lifted g (flow B g a b) y (r + hop x y) (update R x s))) +
          1 / 2 * (a x - b x) * (cross B g x a b r (update R x s) -
            cross B g x b a r (update R x s))) s := by
  obtain ⟨D, hD, h1⟩ := hasDerivAt_cross hB hx a b r R s
  obtain ⟨D', hD', h2⟩ := hasDerivAt_cross hB hx b a r R s
  have h3 : (fun t => flow B g a b x r (update R x t)) = fun t =>
      t * (1 / 2 * (cross B g x a b r (update R x t) + cross B g x b a r (update R x t))) :=
    funext fun t => by rw [flow, ite_eq_right hx, update_self]
  rw [h3]
  refine ((hasDerivAt_id s).mul ((hD.add hD').const_mul (1 / 2))).congr_deriv ?_
  let Q := update R x s
  have h4 : ∑ y, B x y * (lifted g (flow B g a b) y r Q +
      lifted g (flow B g a b) y (r + hop x y) Q) =
        1 / 2 * ((∑ y, B x y * (Q y * (cross B g y a b r Q + cross B g y a b (r + hop x y) Q))) +
          ∑ y, B x y * (Q y * (cross B g y b a r Q + cross B g y b a (r + hop x y) Q))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [lifted_flow, lifted_flow]
    ring
  rw [h4]
  change (1 : ℝ) * (1 / 2 * (cross B g x a b r Q + cross B g x b a r Q)) +
    s * (1 / 2 * (D + D')) = _
  linear_combination 1 / 2 * h1 + 1 / 2 * h2

/-- The equation at `g`. -/
theorem hasDerivAt_start (hB : Coupling B) (a b r : V → ℤ) (R : V → ℝ) (s : ℝ) :
    HasDerivAt (fun t => flow B g a b g r (update R g t))
      (∑ y, B g y * (flow B g a b y r (update R g s) +
        flow B g a b y (r + hop g y) (update R g s))) s := by
  let Q := update R g s
  have h1 : (fun t => flow B g a b g r (update R g t)) =
      fun t => value B (r + a) (update R g t) * value B (r + b) (update R g t) :=
    funext fun t => by
      simp only [flow, cross, ite_true, hop_self, add_zero]
      ring
  rw [h1]
  refine ((hasDerivAt_value hB (r + a) R g s).mul (hasDerivAt_value hB (r + b) R g s)).congr_deriv ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y = g
  · subst hy
    rw [hB.loop]
    ring
  have h2 (c d : V → ℤ) : cross B g y c d r Q = value B (r + c + hop y g) Q * value B (r + d) Q := by
    rw [cross, add_right_comm]
  have h3 (c d : V → ℤ) : cross B g y c d (r + hop g y) Q =
      value B (r + c) Q * value B (r + d + hop g y) Q := by
    rw [cross, add_assoc r, hop_add, hop_self, add_zero, add_right_comm r]
  have h4 : Q y = R y := update_of_ne hy _ _
  simp only [flow, ite_eq_right hy]
  change _ = B g y * (Q y * (1 / 2 * (cross B g y a b r Q + cross B g y b a r Q)) +
    Q y * (1 / 2 * (cross B g y a b (r + hop g y) Q + cross B g y b a (r + hop g y) Q)))
  rw [h2, h2, h3, h3, h4]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
