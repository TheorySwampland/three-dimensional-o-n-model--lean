module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Polynomial
public import Init.Grind.Ring.Kronecker

/-! Integer polynomial identities for the four-point test. The variables
are `√2 E`, `Δ` and `l`. Both expressions carry a factor of 32, so the
parity convention of the energy table requires no division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Expression

open Finset Lean.Grind.CommRing

/-- Evaluation in the three variables of the coefficient check. -/
def read (E Δ L : ℝ) (e : Expr) : ℝ :=
  e.denote (.branch 1 (.leaf (Real.sqrt 2 * E)) (.branch 2 (.leaf Δ) (.leaf L)))

variable (E Δ L : ℝ)

@[simp] theorem read_int (k : ℤ) : read E Δ L (.intCast k) = k := rfl
@[simp] theorem read_nat (k : ℕ) : read E Δ L (.natCast k) = k := rfl
@[simp] theorem read_E : read E Δ L (.var 0) = Real.sqrt 2 * E := rfl
@[simp] theorem read_Δ : read E Δ L (.var 1) = Δ := rfl
@[simp] theorem read_L : read E Δ L (.var 2) = L := rfl
@[simp] theorem read_add (a b : Expr) :
    read E Δ L (.add a b) = read E Δ L a + read E Δ L b := rfl
@[simp] theorem read_sub (a b : Expr) :
    read E Δ L (.sub a b) = read E Δ L a - read E Δ L b := rfl
@[simp] theorem read_mul (a b : Expr) :
    read E Δ L (.mul a b) = read E Δ L a * read E Δ L b := rfl
@[simp] theorem read_pow (a : Expr) (n : ℕ) :
    read E Δ L (.pow a n) = read E Δ L a ^ n := rfl

def total (n : ℕ) (f : ℕ → Expr) : Expr :=
  Nat.rec (.natCast 0) (fun j t => .add t (f j)) n

@[simp] theorem read_total (n : ℕ) (f : ℕ → Expr) :
    read E Δ L (total n f) = ∑ j ∈ range n, read E Δ L (f j) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change read E Δ L (.add (total n f) (f n)) = _
    rw [read_add, ih, sum_range_succ]

/-- At stage `n`, retain all derivative orders through `n`. This implements
the same triangular recurrence as `jet` with structural recursion. -/
def derivatives (A : Expr) (n : ℕ) : ℕ → Expr :=
  Nat.rec (motive := fun _ => ℕ → Expr) (fun _ => .natCast 1) (fun i prev k =>
    if k = i + 1 then
      .add (.mul (.mul (.intCast (-2)) (.var 1)) (prev i))
        (.mul A (total (i + 1) fun j =>
          .mul (.intCast (i.choose j * slope j)) (prev (i - j))))
    else prev k) n

theorem read_derivatives {A : Expr} {y : ℝ} (h : read E Δ L A = Real.sqrt 2 * y)
    {n k : ℕ} (hk : k ≤ n) :
    read E Δ L (derivatives A n k) = jet Δ y k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k
    simp [derivatives, jet]
  | succ n ih =>
    by_cases he : k = n + 1
    · subst k
      rw [jet]
      simp only [derivatives, ite_true, read_add, read_mul, read_int, read_Δ,
        read_total, h, Int.cast_neg, Int.cast_ofNat, Int.cast_mul, Int.cast_natCast]
      change -2 * Δ * read E Δ L (derivatives A n n) + Real.sqrt 2 * y *
        (∑ j ∈ range (n + 1), (n.choose j : ℝ) * (slope j : ℝ) *
          read E Δ L (derivatives A n (n - j))) = _
      rw [ih le_rfl]
      congr 2
      exact sum_congr rfl fun _ _ => by rw [ih (by omega)]
    · have : derivatives A (n + 1) k = derivatives A n k := by
        simp only [derivatives, he, ite_false]
      rw [this, ih (by omega)]

/-- The mixed derivative evaluated at node `j` of the quadrature. -/
def node (j : ℕ) (r : Row) : Expr :=
  .mul (.natCast (2 ^ (11 - (r.a + r.b))))
    (.mul (derivatives (.add (.var 0) (.natCast j)) r.a r.a)
      (derivatives (.sub (.var 0) (.natCast j)) r.b r.b))

theorem read_node (j : ℕ) (r : Row) :
    read E Δ L (node j r) = sample r Δ E j := by
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have ha : read E Δ L (.add (.var 0) (.natCast j)) =
      Real.sqrt 2 * (E + j / Real.sqrt 2) := by
    rw [read_add, read_E, read_nat, mul_add, mul_div_cancel₀ _ hs]
  have hb : read E Δ L (.sub (.var 0) (.natCast j)) =
      Real.sqrt 2 * (E - j / Real.sqrt 2) := by
    rw [read_sub, read_E, read_nat, mul_sub, mul_div_cancel₀ _ hs]
  simp only [node, read_mul, read_nat, Nat.cast_pow, Nat.cast_ofNat,
    read_derivatives _ _ _ ha le_rfl, read_derivatives _ _ _ hb le_rfl, sample]

/-- A channel of the crossing functional before angular averaging. -/
def channel (c : List (ℤ × Row)) (g : Sector) (j : ℕ) : Expr :=
  c.foldr (fun p t => .add (.mul (.intCast (p.1 * p.2.sign g)) (node j p.2)) t) (.natCast 0)

theorem read_channel (c : List (ℤ × Row)) (g : Sector) (j : ℕ) :
    read E Δ L (channel c g j) = atNode c g Δ E j := by
  induction c with
  | nil => simp [channel, atNode]
  | cons p c ih =>
    change read E Δ L (.add (.mul (.intCast (p.1 * p.2.sign g)) (node j p.2))
      (channel c g j)) = _
    rw [read_add, read_mul, read_int, Int.cast_mul, read_node, ih]
    rfl

/-- Expression computed from the derivative functional. -/
def functional (c : List (ℤ × Row)) (g : Sector) : Expr :=
  .mul (.natCast 32) (total 12 fun j =>
    .mul (total 11 fun b => .mul (.intCast (weightCoeff j b)) (.pow (.var 2) b))
      (channel c g j))

theorem read_functional {c : List (ℤ × Row)} (hc : ∀ p ∈ c, p.2.Admissible)
    (g : Sector) (l : ℕ) :
    read E Δ l (functional c g) =
      32 * ((4 ^ 11 * (Nat.factorial 11 : ℝ)) * combine c g Δ E l) := by
  simp only [functional, read_mul, read_nat, Nat.cast_ofNat, read_total, read_int,
    read_pow, read_L, read_channel]
  exact congrArg (fun x : ℝ => 32 * x) (combine_quadrature hc g Δ E l)

/-- The integer table with its implicit `√2` for odd energy powers. -/
def expansion (C : Table) : Expr :=
  total 12 fun a => total (12 - a) fun b => total (12 - a - b) fun c =>
    .mul (.mul (.mul (.intCast (C a b c * 2 ^ (5 - a / 2))) (.pow (.var 0) a))
      (.pow (.var 2) b)) (.pow (.var 1) c)

private theorem scale_energy {a : ℕ} (ha : a < 12) :
    2 ^ (5 - a / 2) * (Real.sqrt 2 * E) ^ a =
      32 * (if a % 2 = 0 then 1 else Real.sqrt 2) * E ^ a := by
  have h : Real.sqrt 2 ^ a = 2 ^ (a / 2) * (if a % 2 = 0 then 1 else Real.sqrt 2) := by
    conv_lhs => arg 2; rw [show a = 2 * (a / 2) + a % 2 by omega]
    rw [pow_add, pow_mul, Real.sq_sqrt (by norm_num)]
    split
    · rename_i he; rw [he, pow_zero]
    · rw [show a % 2 = 1 by omega, pow_one]
  rw [mul_pow, h, ← mul_assoc, ← mul_assoc, ← pow_add, show 5 - a / 2 + a / 2 = 5 by omega]
  norm_num

theorem read_expansion (C : Table) :
    read E Δ L (expansion C) = 32 * polynomial C Δ E L := by
  simp only [expansion, read_total, read_mul, read_int, read_pow, read_E, read_Δ, read_L,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat, polynomial, mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [mul_assoc (C a b c : ℝ), scale_energy E (mem_range.mp ha)]
  ring

/-- Lean's verified Kronecker substitution, including the degree and
coefficient bounds required for the integer evaluation to be injective. -/
def agrees (C : Table) (c : List (ℤ × Row)) (g : Sector) : Bool :=
  let a := expansion C
  let b := functional c g
  Expr.degOk_k 22 a b && Expr.kronOk_k 176 a b &&
    decide (a.kronEval_k 176 22 = b.kronEval_k 176 22)

theorem agrees_sound {C : Table} {c : List (ℤ × Row)} {g : Sector}
    (h : agrees C c g = true) (hc : ∀ p ∈ c, p.2.Admissible) (l : ℕ) :
    polynomial C Δ E l = (4 ^ 11 * (Nat.factorial 11 : ℝ)) * combine c g Δ E l := by
  simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at h
  have he : read E Δ l (expansion C) = read E Δ l (functional c g) :=
    Expr.eq_of_kron _ 176 22 _ _ h.1.1 h.1.2 h.2
  rw [read_expansion, read_functional _ _ hc] at he
  exact mul_left_cancel₀ (by norm_num : (32 : ℝ) ≠ 0) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Expression
