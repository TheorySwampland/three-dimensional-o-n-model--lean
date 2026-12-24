module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Chain
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Tactic.Linarith

/-! A nearest-neighbour chain on a finite product of finite linear orders. The
weight is the exponential of a function with increasing differences in
different coordinates. The rate towards a neighbour is the square root of the
ratio of the weights. The chain is reversible, and for small steps it preserves
increasing functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap

open scoped Classical

variable {V G : Type} [Fintype V] [LinearOrder G] [Fintype G]
  [SuccOrder G] [PredOrder G]

/-- One step up in the coordinate `i`. It does nothing at the largest value. -/
def up (i : V) (x : V → G) : V → G := Function.update x i (Order.succ (x i))

/-- One step down in the coordinate `i`. It does nothing at the smallest value. -/
def down (i : V) (x : V → G) : V → G := Function.update x i (Order.pred (x i))

omit [Fintype V] [Fintype G] [PredOrder G] in
theorem le_up (i : V) (x : V → G) : x ≤ up i x := by
  intro j
  by_cases h : j = i
  · subst h
    simpa [up] using Order.le_succ _
  · simp [up, h]

omit [Fintype V] [Fintype G] [SuccOrder G] in
theorem down_le (i : V) (x : V → G) : down i x ≤ x := by
  intro j
  by_cases h : j = i
  · subst h
    simpa [down] using Order.pred_le _
  · simp [down, h]

omit [Fintype V] [Fintype G] [PredOrder G] in
theorem up_mono (i : V) {x y : V → G} (h : x ≤ y) : up i x ≤ up i y := by
  intro j
  by_cases hj : j = i
  · subst hj
    simpa [up] using Order.succ_le_succ (h _)
  · simpa [up, hj] using h j

omit [Fintype V] [Fintype G] [SuccOrder G] in
theorem down_mono (i : V) {x y : V → G} (h : x ≤ y) : down i x ≤ down i y := by
  intro j
  by_cases hj : j = i
  · subst hj
    simpa [down] using Order.pred_le_pred (h _)
  · simpa [down, hj] using h j

theorem sum_up_filter (i : V) (Ψ : (V → G) → (V → G) → ℝ) :
    ∑ x with ¬IsMax (x i), Ψ x (up i x) = ∑ y with ¬IsMin (y i), Ψ (down i y) y := by
  have e1 (x : V → G) (hx : ¬IsMax (x i)) : down i (up i x) = x := by
    simp [down, up, Order.pred_succ_of_not_isMax hx]
  have e2 (x : V → G) (hx : ¬IsMin (x i)) : up i (down i x) = x := by
    simp [down, up, Order.succ_pred_of_not_isMin hx]
  refine Finset.sum_nbij' (up i) (down i) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx' : ¬IsMax (x i) := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [up] using fun hm : IsMin (Order.succ (x i)) =>
      (Order.lt_succ_of_not_isMax hx').not_isMin hm
  · intro x hx
    have hx' : ¬IsMin (x i) := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [down] using fun hm : IsMax (Order.pred (x i)) =>
      (Order.pred_lt_of_not_isMin hx').not_isMax hm
  · exact fun x hx => e1 x (Finset.mem_filter.mp hx).2
  · exact fun x hx => e2 x (Finset.mem_filter.mp hx).2
  · exact fun x hx => by rw [e1 x (Finset.mem_filter.mp hx).2]

omit [Fintype V] [Fintype G] [PredOrder G] in
theorem up_of_isMax {i : V} {x : V → G} (h : IsMax (x i)) : up i x = x := by
  rw [up, h.succ_eq, Function.update_eq_self]

omit [Fintype V] [Fintype G] [SuccOrder G] in
theorem down_of_isMin {i : V} {x : V → G} (h : IsMin (x i)) : down i x = x := by
  rw [down, h.pred_eq, Function.update_eq_self]

/-- Each step up is a step down seen from its end. -/
theorem sum_up (i : V) {Ψ : (V → G) → (V → G) → ℝ} (h0 : ∀ x, Ψ x x = 0) :
    ∑ x, Ψ x (up i x) = ∑ y, Ψ (down i y) y := by
  have h1 : ∑ x, Ψ x (up i x) = ∑ x with ¬IsMax (x i), Ψ x (up i x) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_).symm
    rw [up_of_isMax (not_not.mp fun hn => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)), h0]
  have h2 : ∑ y, Ψ (down i y) y = ∑ y with ¬IsMin (y i), Ψ (down i y) y := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_).symm
    rw [down_of_isMin (not_not.mp fun hn => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)), h0]
  rw [h1, h2, sum_up_filter]

/-- The total increment along a coordinate is the difference of the two ends. -/
theorem sum_increment (i : V) (f : (V → G) → ℝ) :
    ∑ x, (f (up i x) - f x) = ∑ x with IsMax (x i), f x - ∑ x with IsMin (x i), f x := by
  have h1 : ∑ x, (f (up i x) - f x) = ∑ x with ¬IsMax (x i), (f (up i x) - f x) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_).symm
    rw [up_of_isMax (not_not.mp fun hn => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)),
      sub_self]
  have h2 := sum_up_filter i fun _ y => f y
  have h3 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : V → G => IsMax (x i)) f
  have h4 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : V → G => IsMin (x i)) f
  rw [h1, Finset.sum_sub_distrib, h2]
  linarith

/-- The rate from `x` to `y` for the weight `exp ω`. -/
def rate (ω : (V → G) → ℝ) (x y : V → G) : ℝ := Real.exp ((ω y - ω x) / 2)

/-- The symmetric conductance between `x` and `y`. -/
def flow (ω : (V → G) → ℝ) (x y : V → G) : ℝ := Real.exp ((ω x + ω y) / 2)

omit [Fintype V] [LinearOrder G] [Fintype G] [SuccOrder G] [PredOrder G] in
theorem weight_mul_rate (ω : (V → G) → ℝ) (x y : V → G) :
    Real.exp (ω x) * rate ω x y = flow ω x y := by
  rw [rate, flow, ← Real.exp_add]
  congr 1
  ring

omit [Fintype V] [LinearOrder G] [Fintype G] [SuccOrder G] [PredOrder G] in
theorem flow_comm (ω : (V → G) → ℝ) (x y : V → G) : flow ω x y = flow ω y x := by
  rw [flow, flow, add_comm]

/-- One step of the chain. -/
def walk (ω : (V → G) → ℝ) (κ : V → ℝ) : ((V → G) → ℝ) →ₗ[ℝ] (V → G) → ℝ where
  toFun f x := f x + ∑ i, κ i * (rate ω x (up i x) * (f (up i x) - f x) +
    rate ω x (down i x) * (f (down i x) - f x))
  map_add' f g := by
    ext x
    simp only [Pi.add_apply]
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The Dirichlet form of the chain. -/
def form (ω : (V → G) → ℝ) (κ : V → ℝ) (f g : (V → G) → ℝ) : ℝ :=
  ∑ i, κ i * ∑ x, flow ω x (up i x) * ((f (up i x) - f x) * (g (up i x) - g x))

theorem pair_walk (ω : (V → G) → ℝ) (κ : V → ℝ) (f g : (V → G) → ℝ) :
    pair (fun x => Real.exp (ω x)) (walk ω κ f) g =
      pair (fun x => Real.exp (ω x)) f g - form ω κ f g := by
  have h (i : V) : ∑ x, flow ω x (down i x) * ((f (down i x) - f x) * g x) =
      ∑ x, flow ω x (up i x) * ((f x - f (up i x)) * g (up i x)) := by
    rw [sum_up i (Ψ := fun x y => flow ω x y * ((f x - f y) * g y)) fun x => by simp]
    exact Finset.sum_congr rfl fun x _ => by rw [flow_comm]
  have e (x : V → G) : Real.exp (ω x) * (walk ω κ f x * g x) =
      Real.exp (ω x) * (f x * g x) + ∑ i, κ i * (flow ω x (up i x) * ((f (up i x) - f x) * g x) +
        flow ω x (down i x) * ((f (down i x) - f x) * g x)) := by
    simp only [walk, LinearMap.coe_mk, AddHom.coe_mk, add_mul, mul_add, Finset.sum_mul,
      Finset.mul_sum, ← weight_mul_rate]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [pair, e, Finset.sum_add_distrib]
  rw [Finset.sum_comm, form, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, h, ← Finset.sum_add_distrib, ← mul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

omit [PredOrder G] in
theorem form_comm (ω : (V → G) → ℝ) (κ : V → ℝ) (f g : (V → G) → ℝ) :
    form ω κ f g = form ω κ g f := by
  simp only [form, mul_comm (f _ - f _)]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap
end
