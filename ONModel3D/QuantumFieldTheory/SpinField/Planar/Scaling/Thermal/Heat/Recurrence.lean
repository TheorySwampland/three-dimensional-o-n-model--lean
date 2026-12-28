module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Common

/-! Stable dyadic extrapolation in `heated/transfer.md` (1). Factor the
polynomial into normalized factors associated to its real roots.
Each normalized factor reconstructs the next value as a convex combination.
Repeated roots require no separate argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Dyadic

open Filter Set
open scoped Topology

/-- The shift is the contraction of the width by two. -/
def factor (a : ℝ) (x : ℕ → ℝ) (i : ℕ) : ℝ := (x (i+1) - a*x i) / (1-a)

/-- Apply the product of the normalized non-vacuum factors. -/
def eliminate : List ℝ → (ℕ → ℝ) → ℕ → ℝ
  | [], x => x
  | a :: r, x => eliminate r (factor a x)

/-- The price concerns only the first `r.length + 1` samples. -/
def price : List ℝ → ℝ
  | [] => 1
  | a :: r => price r * ((1+a)/(1-a))

def Stable (r : List ℝ) : Prop := ∀ a ∈ r, a ∈ Ico (0 : ℝ) 1

/-- The simple vacuum root is the difference of consecutive filtered
values. Its error is summable on successively smaller dyadic widths. -/
def Remainder (r : List ℝ) (x : ℕ → ℝ) (E q : ℝ) : Prop :=
  ∀ i : ℕ, |eliminate r x (i+1) - eliminate r x i| ≤ E * q ^ i

variable {a q E B L : ℝ} {r : List ℝ} {x : ℕ → ℝ}

private theorem factor_price (ha : a ∈ Ico (0 : ℝ) 1) : 1 ≤ (1+a)/(1-a) := by
  rw [le_div_iff₀ (sub_pos.mpr ha.2)]
  linarith [ha.1]

theorem price_ge (hr : Stable r) : 1 ≤ price r := by
  induction r with
  | nil => exact le_rfl
  | cons a r ih =>
    exact one_le_mul_of_one_le_of_one_le
      (ih fun b hb => hr b (List.mem_cons_of_mem _ hb)) (factor_price (hr a List.mem_cons_self))

/-- Each normalized factor preserves a finite limit. -/
theorem limit (hr : Stable r) (hx : Tendsto x atTop (𝓝 L)) :
    Tendsto (eliminate r x) atTop (𝓝 L) := by
  induction r generalizing x with
  | nil => exact hx
  | cons a r ih =>
    have hd := sub_pos.mpr (hr a List.mem_cons_self).2
    have ht := ((hx.comp (tendsto_add_atTop_nat 1)).sub (hx.const_mul a)).div_const (1-a)
    rw [show (L-a*L)/(1-a) = L by field_simp] at ht
    exact ih (fun b hb => hr b (List.mem_cons_of_mem _ hb)) ht

/-- If the contracted magnetic word has a limit, the value extracted
by the common polynomial has an explicit geometric error. -/
theorem constant (hr : Stable r) (hx : Tendsto x atTop (𝓝 L))
    (hq : q < 1) (he : Remainder r x E q) :
    |eliminate r x 0 - L| ≤ E / (1-q) := by
  rw [← Real.dist_eq]
  exact dist_le_of_le_geometric_of_tendsto₀ q E hq
    (fun i => by rw [dist_comm, Real.dist_eq]; exact he i) (limit hr hx)

private theorem initial (ha : a ∈ Ico (0 : ℝ) 1) {i : ℕ}
    (hi : |x i| ≤ B) (hj : |x (i+1)| ≤ B) :
    |factor a x i| ≤ (1+a)/(1-a) * B := by
  have hd := sub_pos.mpr ha.2
  rw [factor, abs_div, abs_of_pos hd, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hd.le
  rw [abs_mul, abs_of_nonneg ha.1, add_mul, one_mul]
  exact add_le_add hj (mul_le_mul_of_nonneg_left hi ha.1)

private theorem recover (ha : a ∈ Ico (0 : ℝ) 1) (hx : |x 0| ≤ B)
    (hf : ∀ i, |factor a x i| ≤ B) (i : ℕ) : |x i| ≤ B := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    have hd := sub_pos.mpr ha.2
    have he : x (i+1) = a * x i + (1-a) * factor a x i := by
      rw [factor, mul_div_cancel₀ _ hd.ne', add_sub_cancel]
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_pos hd]
    exact (add_le_add (mul_le_mul_of_nonneg_left ih ha.1)
      (mul_le_mul_of_nonneg_left (hf i) hd.le)).trans_eq (by ring)

private theorem telescope (hq : q ∈ Ico (0 : ℝ) 1) (he : Remainder [] x E q)
    (hx : |x 0| ≤ B) (i : ℕ) : |x i| ≤ B + E / (1-q) := by
  have hd := sub_pos.mpr hq.2
  have hE : 0 ≤ E := (abs_nonneg _).trans (by simpa only [pow_zero, mul_one] using he 0)
  have hs (n : ℕ) : |x n| + E * q^n / (1-q) ≤ B + E / (1-q) := by
    induction n with
    | zero => simpa using add_le_add_left hx (E / (1-q))
    | succ n ih =>
      have h' : |x (n+1)| - |x n| ≤ E * q ^ n :=
        (abs_sub_abs_le_abs_sub _ _).trans (he n)
      have hu : E * q ^ (n+1) / (1-q) + E * q^n = E * q^n / (1-q) := by
        rw [pow_succ]
        field_simp
        ring
      linarith only [ih, h', hu]
  exact (le_add_of_nonneg_right (div_nonneg (mul_nonneg hE (pow_nonneg hq.1 i)) hd.le)).trans
    (hs i)

/-- Fixed-width stability for every later contraction, with a constant
independent of how far the recurrence is run. -/
theorem stable (hr : Stable r) (hq : q ∈ Ico (0 : ℝ) 1) (he : Remainder r x E q)
    (hx : ∀ i ≤ r.length, |x i| ≤ B) (n : ℕ) : |x n| ≤ price r * B + E / (1-q) := by
  induction r generalizing x B n with
  | nil => simpa only [price, one_mul] using telescope hq he (hx 0 le_rfl) n
  | cons a r ih =>
    have ha := hr a List.mem_cons_self
    have hb := hx 0 (Nat.zero_le _)
    have hB := (abs_nonneg _).trans hb
    have hE : 0 ≤ E := (abs_nonneg _).trans (by simpa only [pow_zero, mul_one] using he 0)
    apply recover ha _ _ n
    · exact hb.trans ((le_mul_of_one_le_left hB (price_ge hr)).trans
        (le_add_of_nonneg_right (div_nonneg hE (sub_pos.mpr hq.2).le)))
    · intro i
      rw [price, mul_assoc]
      exact ih (fun b h => hr b (List.mem_cons_of_mem _ h)) he
        (fun j hj => initial ha (hx j (by simp; omega)) (hx (j+1) (by simp [hj]))) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Dyadic
