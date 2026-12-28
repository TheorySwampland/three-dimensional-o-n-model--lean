module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Common

/-! Replacing successive complete-history kernels by local kernels.
The variation costs are averaged under the original histories only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

variable {Ω : Type*} {S : Finset Ω} {n i : ℕ} {U V : ℕ → Ω → ℝ}

/-- The complete-path probability from successive conditional probabilities. -/
def path (U : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) := ∏ i ∈ range n, U i x

/-- Probability of the continuation after the i-th record. -/
def suffix (V : ℕ → Ω → ℝ) (n i : ℕ) (x : Ω) := ∏ j ∈ Ico (i+1) n, V j x

/-- A single switch uses the true prefix and the replaced suffix. -/
def charge (U V : ℕ → Ω → ℝ) (n i : ℕ) (x : Ω) :=
  path U i x * |U i x - V i x| * suffix V n i x

private theorem path_error (x : Ω)
    (hu : ∀ i < n, 0 ≤ U i x) (hv : ∀ i < n, 0 ≤ V i x) :
    |path U n x - path V n x| ≤ ∑ i ∈ range n, charge U V n i x := by
  let H (i : ℕ) := path U i x * ∏ j ∈ Ico i n, V j x
  have h₀ : H 0 = path V n x := by simp [H, path]
  have hn : H n = path U n x := by simp [H]
  rw [← h₀, ← hn, ← Real.dist_eq, dist_comm]
  apply dist_le_range_sum_of_dist_le (f := H) n (d := fun i => charge U V n i x)
  intro i hi
  have hi' : H i = path U i x * V i x * suffix V n i x := by
    unfold H suffix
    rw [prod_eq_prod_Ico_succ_bot hi, mul_assoc]
  have hj : H (i+1) = path U i x * U i x * suffix V n i x := by
    unfold H path suffix
    rw [prod_range_succ]
  have hu' : 0 ≤ path U i x :=
    prod_nonneg fun j hj => hu j ((mem_range.mp hj).trans hi)
  have hv' : 0 ≤ suffix V n i x := prod_nonneg fun j hj => hv j (mem_Ico.mp hj).2
  rw [Real.dist_eq, hi', hj, ← sub_mul, ← mul_sub, abs_mul, abs_mul,
    abs_of_nonneg hu', abs_of_nonneg hv', abs_sub_comm]
  exact le_rfl

/-- The comparison at a single step is over the prefix through that
step. The kernel for the remaining observations is normalized on each
such fiber. -/
def Switch (S : Finset Ω) (U V : ℕ → Ω → ℝ) (n i : ℕ) (ε : ℝ) : Prop :=
  ∃ (Y : Type) (_ : DecidableEq Y) (keys : Finset Y) (key : Ω → Y) (cost : Y → ℝ),
    (∀ x ∈ S, key x ∈ keys) ∧
    (∀ x ∈ S, path U i x * |U i x - V i x| = cost (key x)) ∧
    (∀ y ∈ keys, ∑ x ∈ S with key x = y, suffix V n i x = 1) ∧
    ∑ y ∈ keys, cost y ≤ ε

theorem Switch.bound {ε : ℝ} (h : Switch S U V n i ε) :
    ∑ x ∈ S, charge U V n i x ≤ ε := by
  obtain ⟨Y, dec, keys, key, cost, hk, hc, htail, he⟩ := h
  rw [← sum_fiberwise_of_maps_to hk]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) he
  intro y hy
  calc
    _ = ∑ x ∈ S with key x = y, cost y * suffix V n i x := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
      rw [charge, hc x h₁, h₂]
    _ = cost y := by rw [← mul_sum, htail y hy, mul_one]

theorem variation_path {ε : ℕ → ℝ}
    (hu : ∀ i < n, ∀ x ∈ S, 0 ≤ U i x) (hv : ∀ i < n, ∀ x ∈ S, 0 ≤ V i x)
    (he : ∀ i < n, Switch S U V n i (ε i)) :
    variation S (path U n) (path V n) ≤ ∑ i ∈ range n, ε i := by
  refine (sum_le_sum (fun x hx => path_error x (fun i hi => hu i hi x hx)
    (fun i hi => hv i hi x hx))).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun i hi => (he i (mem_range.mp hi)).bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
