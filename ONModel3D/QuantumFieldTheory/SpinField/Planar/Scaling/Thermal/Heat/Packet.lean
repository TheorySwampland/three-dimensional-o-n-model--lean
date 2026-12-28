module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Centered

/-! A single centered heat mark in a magnetic table. Use the same finite
set of magnetic packets and the same extrapolation coefficients on both
columns of the table. This is the cancellation in `heated/local.md` (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Finset

/-- The normalized marked and unmarked columns, with and without a
centered heat insertion. -/
structure Layer where
  U : ℝ
  A : ℝ
  T : ℝ
  H : ℝ

namespace Layer

/-- The heat insertion is on the second layer in the first term. -/
def placement (x y : Layer) : ℝ := x.U * (y.H - y.T) - x.T * (y.A - y.U)

/-- The local product estimate before differencing. -/
structure Local (x : Layer) (P : ℝ) : Prop where
  magnetic : |x.U| ≤ P
  heat : |x.T| ≤ P

/-- The inductive response, including that of the centered heat insertion. -/
structure Response (x : Layer) (P : ℝ) : Prop where
  magnetic : |x.A - x.U| ≤ P
  heat : |x.H - x.T| ≤ P

/-- A fixed finite collection of packets. The entries of `u` are the
respective magnetic means. The entries of `X` and `Y` already contain the
other local legs. The cost `K` varies with the packet scale. -/
structure Replacement (x : Layer) (P w E : ℝ) where
  n : ℕ
  c : Fin n → ℝ
  u : Fin n → ℝ
  X : Fin n → ℝ
  Y : Fin n → ℝ
  K : Fin n → ℝ
  V : ℝ
  first : |x.T - ∑ i, c i * (X i - u i * x.U)| ≤ P * E / 2
  second : |x.H - ∑ i, c i * (Y i - u i * x.A)| ≤ P * E / 2
  table : |x.A - x.U| ≤ V * |w|
  packet : ∀ i, |Y i - X i| ≤ K i * |w|
  size : V ≤ P
  cost : ∑ i, |c i| * (K i + |u i| * V) ≤ P

variable {x y : Layer} {P Q w E : ℝ}

/-- Only magnetic responses appear in the leading term. No bound on
the individual marked heat column is required. -/
theorem Replacement.response (r : x.Replacement P w E) (hP : 0 ≤ P) (hE : 0 ≤ E) :
    x.Response (P * (|w| + E)) := by
  refine ⟨r.table.trans ((mul_le_mul_of_nonneg_right r.size (abs_nonneg w)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE) hP)), ?_⟩
  let F := ∑ i, r.c i * (r.X i - r.u i * x.U)
  let G := ∑ i, r.c i * (r.Y i - r.u i * x.A)
  have ht : |G - F| ≤ P * |w| := by
    unfold G F
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right r.cost (abs_nonneg w)))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub, abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [show (r.Y i - r.u i * x.A) - (r.X i - r.u i * x.U) =
      (r.Y i - r.X i) - r.u i * (x.A - x.U) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, add_mul, mul_assoc]
    exact add_le_add (r.packet i) (mul_le_mul_of_nonneg_left r.table (abs_nonneg _))
  have h₁ : |x.H - G| ≤ P * E / 2 := r.second
  have h₂ : |F - x.T| ≤ P * E / 2 := by rw [abs_sub_comm]; exact r.first
  exact (abs_sub_le x.H G x.T).trans ((add_le_add h₁
    ((abs_sub_le G F x.T).trans (add_le_add ht h₂))).trans_eq (by ring))

theorem bound (hx : x.Local P) (hy : y.Response Q) :
    |placement x y| ≤ 2 * P * Q := by
  have hP := (abs_nonneg _).trans hx.magnetic
  unfold placement
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hx.magnetic hy.heat (abs_nonneg _) hP)
    (mul_le_mul hx.heat hy.magnetic (abs_nonneg _) hP)).trans_eq (by ring)

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
