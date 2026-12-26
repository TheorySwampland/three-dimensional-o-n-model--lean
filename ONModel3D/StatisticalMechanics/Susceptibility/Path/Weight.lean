module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Single

/-! Countably additive weights on the possible counts of a walk or a slot
configuration. Multiplication adds the counts of two independent pieces.
All sums are nonnegative until the spin integrals have been identified. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path

open scoped ENNReal

structure Weight (M : Type) where
  read : (M → ℝ≥0∞) → ℝ≥0∞
  read_tsum : ∀ {ι : Type} (F : ι → M → ℝ≥0∞), read (fun m => ∑' i, F i m) = ∑' i, read (F i)
  read_scale : ∀ (a : ℝ≥0∞) (F : M → ℝ≥0∞), read (fun m => a * F m) = a * read F

namespace Weight

variable {M : Type} (P Q : Weight M)

@[ext]
theorem ext (h : ∀ F, P.read F = Q.read F) : P = Q := by
  cases P
  cases Q
  congr 1
  exact funext h

open Classical in
def mass (x : M) : ℝ≥0∞ := P.read fun y => if x = y then 1 else 0

theorem expand (F : M → ℝ≥0∞) : P.read F = ∑' x, P.mass x * F x := by
  classical
  have h : F = fun y => ∑' x, F x * (if x = y then 1 else 0) := by
    funext y
    rw [tsum_eq_single y fun x hx => by simp [hx]]
    simp
  conv_lhs => rw [h]
  rw [P.read_tsum (fun x y => F x * (if x = y then 1 else 0))]
  exact tsum_congr fun x => (P.read_scale _ _).trans (mul_comm _ _)

theorem mass_ext (h : ∀ x, P.mass x = Q.mass x) : P = Q := by
  apply ext
  intro F
  rw [P.expand, Q.expand]
  simp only [h]

@[simp] theorem read_nil : P.read (fun _ => 0) = 0 := by
  rw [P.expand]
  simp

theorem read_add (F G : M → ℝ≥0∞) :
    P.read (fun x => F x + G x) = P.read F + P.read G := by
  rw [P.expand, P.expand F, P.expand G]
  simp only [mul_add, tsum_add]

theorem commute (F : M → M → ℝ≥0∞) :
    P.read (fun x => Q.read (F x)) = Q.read (fun y => P.read fun x => F x y) := by
  simp only [expand, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _

instance : Zero (Weight M) := ⟨⟨fun _ => 0, by simp, by simp⟩⟩

instance : Add (Weight M) := ⟨fun P Q =>
  ⟨fun F => P.read F + Q.read F,
    fun F => by rw [P.read_tsum F, Q.read_tsum F, tsum_add],
    fun a F => by rw [P.read_scale, Q.read_scale, mul_add]⟩⟩

@[simp] theorem zero_read (F : M → ℝ≥0∞) : (0 : Weight M).read F = 0 := rfl

@[simp] theorem add_read (F : M → ℝ≥0∞) : (P + Q).read F = P.read F + Q.read F := rfl

instance : AddCommMonoid (Weight M) where
  add_assoc P Q R := ext _ _ fun F => add_assoc _ _ _
  zero_add P := ext _ _ fun F => zero_add _
  add_zero P := ext _ _ fun F => add_zero _
  add_comm P Q := ext _ _ fun F => add_comm _ _
  nsmul := nsmulRec

theorem sum_read {ι : Type} (S : Finset ι) (p : ι → Weight M) (F : M → ℝ≥0∞) :
    (∑ i ∈ S, p i).read F = ∑ i ∈ S, (p i).read F := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [hi, ih]

/-- The countable superposition of weights. -/
def series {ι : Type} (p : ι → Weight M) : Weight M where
  read F := ∑' i, (p i).read F
  read_tsum F := by
    simp only [read_tsum _ F]
    exact tsum_comm
  read_scale a F := by simp only [read_scale, ENNReal.tsum_mul_left]

theorem series_read {ι : Type} (p : ι → Weight M) (F : M → ℝ≥0∞) :
    (series p).read F = ∑' i, (p i).read F := rfl

theorem series_succ (p : ℕ → Weight M) :
    series p = p 0 + series (fun n => p (n + 1)) := by
  exact ext _ _ fun F => tsum_eq_zero_add' CompleteLattice.summable

/-- A single configuration with multiplicity one. -/
def point (x : M) : Weight M := ⟨fun F => F x, fun _ => rfl, fun _ _ => rfl⟩

@[simp] theorem point_read (x : M) (F : M → ℝ≥0∞) : (point x).read F = F x := rfl

variable [AddCommMonoid M]

instance : One (Weight M) := ⟨point 0⟩

instance : Mul (Weight M) := ⟨fun P Q =>
  ⟨fun F => P.read fun x => Q.read fun y => F (x + y),
    fun F => by
      have h (x : M) := Q.read_tsum (fun i y => F i (x + y))
      simp only [h]
      exact P.read_tsum (fun i x => Q.read fun y => F i (x + y)),
    fun a F => by simp only [read_scale]⟩⟩

theorem mul_read (F : M → ℝ≥0∞) :
    (P * Q).read F = P.read fun x => Q.read fun y => F (x + y) := rfl

@[simp] theorem one_read (F : M → ℝ≥0∞) : (1 : Weight M).read F = F 0 := rfl

instance : CommSemiring (Weight M) where
  mul_assoc P Q R := ext _ _ fun F => by simp only [mul_read, add_assoc]
  one_mul P := ext _ _ fun F => by simp only [mul_read, one_read, zero_add]
  mul_one P := ext _ _ fun F => by simp only [mul_read, one_read, add_zero]
  zero_mul P := ext _ _ fun F => rfl
  mul_zero P := ext _ _ fun F => by simp only [mul_read, zero_read, read_nil]
  left_distrib P Q R := ext _ _ fun F => by simp only [mul_read, add_read, read_add]
  right_distrib P Q R := ext _ _ fun F => rfl
  mul_comm P Q := ext _ _ fun F => by
    rw [mul_read, mul_read, P.commute Q (fun x y => F (x + y))]
    simp only [add_comm]

theorem mul_series {ι : Type} (p : ι → Weight M) :
    P * series p = series (fun i => P * p i) := by
  exact ext _ _ fun F => P.read_tsum (fun i x => (p i).read fun y => F (x + y))

@[simp] theorem point_mul_point (x y : M) : point x * point y = point (x + y) := by
  exact ext _ _ fun _ => rfl

/-- Multiplicities acting as coefficients of the convolution semiring. -/
def scalar : ℝ≥0∞ →+* Weight M where
  toFun a := ⟨fun F => a * F 0, fun _ => ENNReal.tsum_mul_left.symm,
    fun _ _ => mul_left_comm _ _ _⟩
  map_one' := ext _ _ fun F => one_mul _
  map_mul' _ _ := ext _ _ fun F => by simp [mul_read, mul_assoc]
  map_zero' := ext _ _ fun F => zero_mul _
  map_add' _ _ := ext _ _ fun F => add_mul _ _ _

@[simp] theorem scalar_read (a : ℝ≥0∞) (F : M → ℝ≥0∞) :
    (scalar a).read F = a * F (0 : M) := rfl

theorem scalar_mul_read (a : ℝ≥0∞) (F : M → ℝ≥0∞) :
    (scalar a * P).read F = a * P.read F := by simp [mul_read]

theorem point_mul_read (x : M) (F : M → ℝ≥0∞) :
    (point x * P).read F = P.read fun y => F (x + y) := rfl

end Weight

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Path
end
