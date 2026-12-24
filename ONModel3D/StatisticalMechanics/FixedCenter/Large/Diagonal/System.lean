module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Pair

/-! The linear system for a square of a sum of single charges in two copies.
At zero field the solution is a square, and all coefficients of the system are
nonnegative, uniform-phase-diagram/arm/diagonal.md, (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The radii between zero and one. -/
def box (V : Type) : Set (V → ℝ) := {R | ∀ x, R x ∈ Set.Icc (0 : ℝ) 1}

/-- A bounded solution of the linear system in all radii, equal to `F` when the radius
at `g` is zero. -/
structure Solution (B : V → V → ℝ) (g : V) (u : V → (V → ℤ) → (V → ℝ) → ℝ)
    (F : (V → ℤ) → (V → ℝ) → ℝ) : Prop where
  continuous : ∀ x r, Continuous (u x r)
  bound : ∃ C, ∀ x r, ∀ R ∈ box V, |u x r R| ≤ C
  start : ∀ r R s, HasDerivAt (fun t => u g r (update R g t))
    (∑ y, B g y * (u y r (update R g s) + u y (r + hop g y) (update R g s))) s
  step : ∀ x ≠ g, ∀ r R s, HasDerivAt (fun t => u x r (update R x t))
    (s * ∑ y, B x y * (lifted g u y r (update R x s) +
      lifted g u y (r + hop x y) (update R x s))) s
  zero : ∀ x ≠ g, ∀ r R, u x r (update R x 0) = 0
  base : ∀ r R, u g r (update R g 0) = F r R

variable {B : V → V → ℝ} {g : V}

omit [Fintype V] in
theorem lifted_sum {ι : Type*} (T : Finset ι) (c : ι → ℝ) (u : ι → V → (V → ℤ) → (V → ℝ) → ℝ)
    (y : V) (r : V → ℤ) (R : V → ℝ) :
    lifted g (fun x r R => ∑ i ∈ T, c i * u i x r R) y r R = ∑ i ∈ T, c i * lifted g (u i) y r R := by
  unfold lifted
  split_ifs
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rfl

/-- Finite linear combinations of solutions. -/
theorem Solution.sum {ι : Type*} (T : Finset ι) (c : ι → ℝ) {u : ι → V → (V → ℤ) → (V → ℝ) → ℝ}
    {F : ι → (V → ℤ) → (V → ℝ) → ℝ} (h : ∀ i ∈ T, Solution B g (u i) (F i)) :
    Solution B g (fun x r R => ∑ i ∈ T, c i * u i x r R) (fun r R => ∑ i ∈ T, c i * F i r R) where
  continuous x r := continuous_finsetSum _ fun i hi => continuous_const.mul ((h i hi).continuous x r)
  bound := by
    choose! C hC using fun i hi => (h i hi).bound
    refine ⟨∑ i ∈ T, |c i| * C i, fun x r R hR => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi => ?_)⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC i hi x r R hR) (abs_nonneg _)
  start r R s := by
    refine (HasDerivAt.fun_sum fun i hi => ((h i hi).start r R s).const_mul (c i)).congr_deriv ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
  step x hx r R s := by
    refine (HasDerivAt.fun_sum fun i hi => ((h i hi).step x hx r R s).const_mul (c i)).congr_deriv ?_
    simp only [lifted_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
  zero x hx r R := Finset.sum_eq_zero fun i hi => by rw [(h i hi).zero x hx, mul_zero]
  base r R := Finset.sum_congr rfl fun i hi => by rw [(h i hi).base]

theorem continuous_flow (a b : V → ℤ) (x : V) (r : V → ℤ) : Continuous (flow B g a b x r) := by
  have hc (a b : V → ℤ) : Continuous (cross B g x a b r) :=
    (continuous_value B _).mul (continuous_value B _)
  refine Continuous.mul ?_ (continuous_const.mul ((hc a b).add (hc b a)))
  split_ifs
  · exact continuous_const
  · exact continuous_apply x

theorem abs_flow_le (hB : Coupling B) (a b : V → ℤ) (x : V) (r : V → ℤ) {R : V → ℝ}
    (hR : R ∈ box V) : |flow B g a b x r R| ≤ Real.exp (∑ x, ∑ y, B x y) ^ 2 := by
  let C := Real.exp (∑ x, ∑ y, B x y)
  have hc (a b : V → ℤ) : |cross B g x a b r R| ≤ C ^ 2 := by
    rw [cross, abs_mul, sq]
    exact mul_le_mul (abs_value_le hB _ hR) (abs_value_le hB _ hR) (abs_nonneg _)
      (Real.exp_pos _).le
  have h1 : |(if x = g then 1 else R x : ℝ)| ≤ 1 := by
    split_ifs
    · rw [abs_one]
    · exact abs_le.mpr ⟨by linarith only [(hR x).1], (hR x).2⟩
  have h2 : |1 / 2 * (cross B g x a b r R + cross B g x b a r R)| ≤ C ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [abs_add_le (cross B g x a b r R) (cross B g x b a r R), hc a b, hc b a]
  rw [flow, abs_mul]
  exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The product of two equal characters. -/
theorem solution_same (hB : Coupling B) (a : V → ℤ) :
    Solution B g (flow B g a a) fun r R => value B (r + a) (update R g 0) ^ 2 where
  continuous := continuous_flow a a
  bound := ⟨_, fun x r _ hR => abs_flow_le hB a a x r hR⟩
  start := hasDerivAt_start hB a a
  step x hx r R s := by
    refine (hasDerivAt_flow hB hx a a r R s).congr_deriv ?_
    ring
  zero x hx r R := by rw [flow, ite_eq_right hx, update_self, zero_mul]
  base r R := by
    simp only [flow, cross, ite_true, hop_self, add_zero]
    ring

/-- The mixed product of two charges and the product of their sum with zero. -/
def mixed (B : V → V → ℝ) (g k l : V) (x : V) (r : V → ℤ) (R : V → ℝ) : ℝ :=
  R k * R l * (flow B g (hop k g) (hop l g) x r R - flow B g 0 (hop k g + hop l g) x r R)

omit [Fintype V] in
theorem hop_source {x k : V} (hx : x ≠ g) : (hop k g x : ℝ) = if x = k then -1 else 0 := by
  rw [hop, Pi.sub_apply, Pi.single_eq_of_ne hx, zero_sub, Pi.single_apply]
  split_ifs <;> simp

theorem hasDerivAt_mixed (hB : Coupling B) {k l x : V} (hx : x ≠ g) (r : V → ℤ) (R : V → ℝ)
    (s : ℝ) : HasDerivAt (fun t => mixed B g k l x r (update R x t))
      (s * ∑ y, B x y * (lifted g (mixed B g k l) y r (update R x s) +
        lifted g (mixed B g k l) y (r + hop x y) (update R x s))) s := by
  let Q := update R x s
  have hq (j : V) : HasDerivAt (fun t => update R x t j) (if x = j then 1 else 0) s := by
    by_cases h : x = j
    · subst h
      simpa using hasDerivAt_id' s
    · simpa [h, update_of_ne (Ne.symm h)] using hasDerivAt_const s (R j)
  have h1 := hasDerivAt_flow hB hx (hop k g) (hop l g) r R s
  have h2 := hasDerivAt_flow hB hx 0 (hop k g + hop l g) r R s
  refine (((hq k).mul (hq l)).mul (h1.sub h2)).congr_deriv ?_
  have h3 (y : V) (r : V → ℤ) : lifted g (mixed B g k l) y r Q = Q k * Q l *
      (lifted g (flow B g (hop k g) (hop l g)) y r Q -
        lifted g (flow B g 0 (hop k g + hop l g)) y r Q) := by
    unfold lifted mixed
    split_ifs <;> ring
  have h4 : ∑ y, B x y * (lifted g (mixed B g k l) y r Q +
      lifted g (mixed B g k l) y (r + hop x y) Q) = Q k * Q l *
        ((∑ y, B x y * (lifted g (flow B g (hop k g) (hop l g)) y r Q +
          lifted g (flow B g (hop k g) (hop l g)) y (r + hop x y) Q)) -
        ∑ y, B x y * (lifted g (flow B g 0 (hop k g + hop l g)) y r Q +
          lifted g (flow B g 0 (hop k g + hop l g)) y (r + hop x y) Q)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [h3, h3]
    ring
  rw [h4]
  let P := cross B g x (hop k g) (hop l g) r Q
  let P' := cross B g x (hop l g) (hop k g) r Q
  let W := cross B g x 0 (hop k g + hop l g) r Q
  let W' := cross B g x (hop k g + hop l g) 0 r Q
  have hs : Q x = s := update_self _ _ _
  have h5 : flow B g (hop k g) (hop l g) x r Q = s * (1 / 2 * (P + P')) := by
    rw [flow, ite_eq_right hx, hs]
  have h6 : flow B g 0 (hop k g + hop l g) x r Q = s * (1 / 2 * (W + W')) := by
    rw [flow, ite_eq_right hx, hs]
  have hk : x = k → P' = W := by
    intro h
    change value B _ Q * value B _ Q = value B _ Q * value B _ Q
    rw [← h, add_zero, mul_comm]
    congr 2
    abel
  have hl : x = l → P = W := by
    intro h
    change value B _ Q * value B _ Q = value B _ Q * value B _ Q
    rw [← h, add_zero, mul_comm]
    congr 2
    abel
  change (((if x = k then 1 else 0) * Q l + Q k * (if x = l then 1 else 0)) *
    (flow B g (hop k g) (hop l g) x r Q - flow B g 0 (hop k g + hop l g) x r Q) + Q k * Q l *
      ((s * _ + 1 / 2 * ((hop k g x : ℝ) - hop l g x) * (P - P')) -
        (s * _ + 1 / 2 * (((0 : V → ℤ) x : ℝ) - (hop k g + hop l g) x) * (W - W')))) = _
  have h7 : ((hop k g + hop l g) x : ℝ) = (if x = k then -1 else 0) + if x = l then -1 else 0 := by
    rw [Pi.add_apply, Int.cast_add, hop_source hx, hop_source hx]
  rw [h5, h6, h7, hop_source hx, hop_source hx, Pi.zero_apply, Int.cast_zero]
  by_cases h8 : x = k <;> by_cases h9 : x = l
  · have e1 : Q k = s := h8 ▸ hs
    have e2 : Q l = s := h9 ▸ hs
    simp only [ite_eq_left h8, ite_eq_left h9]
    rw [e1, e2, hk h8, hl h9]
    ring
  · have e1 : Q k = s := h8 ▸ hs
    simp only [ite_eq_left h8, ite_eq_right h9]
    rw [e1, hk h8]
    ring
  · have e2 : Q l = s := h9 ▸ hs
    simp only [ite_eq_right h8, ite_eq_left h9]
    rw [e2, hl h9]
    ring
  · simp only [ite_eq_right h8, ite_eq_right h9]
    ring

/-- At radius zero only integrals without charge at the site remain. -/
theorem value_neutral (hB : Coupling B) (r : V → ℤ) (R : V → ℝ) (x : V) (hr : r x ≠ 0) :
    value B r (update R x 0) = 0 := by
  have h := charge_value hB r (update R x 0) x
  rw [update_self, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hr)

theorem solution_mixed (hB : Coupling B) {k l : V} (hk : k ≠ g) (hl : l ≠ g) :
    Solution B g (mixed B g k l) fun r R => (R k * value B (r + hop k g) (update R g 0)) *
      (R l * value B (r + hop l g) (update R g 0)) where
  continuous x r := ((continuous_apply k).mul (continuous_apply l)).mul
    ((continuous_flow _ _ x r).sub (continuous_flow _ _ x r))
  bound := by
    refine ⟨1 * (Real.exp (∑ x, ∑ y, B x y) ^ 2 + Real.exp (∑ x, ∑ y, B x y) ^ 2),
      fun x r R hR => ?_⟩
    rw [mixed, abs_mul, abs_mul, abs_of_nonneg (hR k).1, abs_of_nonneg (hR l).1]
    refine mul_le_mul ((mul_le_mul (hR k).2 (hR l).2 (hR l).1 zero_le_one).trans_eq (one_mul 1))
      ((abs_sub _ _).trans (add_le_add (abs_flow_le hB _ _ x r hR) (abs_flow_le hB _ _ x r hR)))
      (abs_nonneg _) zero_le_one
  start r R s := by
    have h := ((hasDerivAt_start (g := g) hB (hop k g) (hop l g) r R s).sub
      (hasDerivAt_start (g := g) hB 0 (hop k g + hop l g) r R s)).const_mul (R k * R l)
    have h1 : (fun t => mixed B g k l g r (update R g t)) = fun t => R k * R l *
        (flow B g (hop k g) (hop l g) g r (update R g t) -
          flow B g 0 (hop k g + hop l g) g r (update R g t)) :=
      funext fun t => by rw [mixed, update_of_ne hk, update_of_ne hl]
    rw [h1]
    refine h.congr_deriv ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [mixed, update_of_ne hk, update_of_ne hl]
    ring
  step x hx r R s := hasDerivAt_mixed hB hx r R s
  zero x hx r R := by
    simp only [mixed, flow, ite_eq_right hx, update_self]
    ring
  base r R := by
    simp only [mixed, flow, cross, ite_true, hop_self, add_zero, update_of_ne hk, update_of_ne hl]
    have h : value B r (update R g 0) * value B (r + (hop k g + hop l g)) (update R g 0) = 0 := by
      by_cases hr : r g = 0
      · rw [value_neutral hB (r + (hop k g + hop l g)) R g, mul_zero]
        simp [hop, hr, Pi.single_eq_of_ne hk.symm, Pi.single_eq_of_ne hl.symm]
      · rw [value_neutral hB r R g hr, zero_mul]
    linear_combination -(R k * R l) * h

/-- The sum of all charges at the sites with real coefficients. -/
def single (B : V → V → ℝ) (g : V) (w : V → ℝ) (r : V → ℤ) (R : V → ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.erase g, w k * (R k * value B (r + hop k g) (update R g 0))

/-- The solution for the square of a sum of charges. -/
def square (B : V → V → ℝ) (g : V) (w : V → ℝ) (x : V) (r : V → ℤ) (R : V → ℝ) : ℝ :=
  ∑ p ∈ Finset.univ.erase g ×ˢ Finset.univ.erase g, w p.1 * w p.2 * mixed B g p.1 p.2 x r R

theorem solution_square (hB : Coupling B) (w : V → ℝ) :
    Solution B g (square B g w) fun r R => single B g w r R ^ 2 := by
  have h := Solution.sum (B := B) (g := g) (Finset.univ.erase g ×ˢ Finset.univ.erase g)
    (fun p => w p.1 * w p.2) (u := fun p => mixed B g p.1 p.2) (F := fun p r R =>
      (R p.1 * value B (r + hop p.1 g) (update R g 0)) *
        (R p.2 * value B (r + hop p.2 g) (update R g 0))) fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      exact solution_mixed hB (Finset.ne_of_mem_erase h1) (Finset.ne_of_mem_erase h2)
  have h1 : (fun (r : V → ℤ) (R : V → ℝ) => single B g w r R ^ 2) = fun r R =>
      ∑ p ∈ Finset.univ.erase g ×ˢ Finset.univ.erase g, w p.1 * w p.2 *
        ((R p.1 * value B (r + hop p.1 g) (update R g 0)) *
          (R p.2 * value B (r + hop p.2 g) (update R g 0))) := by
    funext r R
    rw [sq, single, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [h1]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
