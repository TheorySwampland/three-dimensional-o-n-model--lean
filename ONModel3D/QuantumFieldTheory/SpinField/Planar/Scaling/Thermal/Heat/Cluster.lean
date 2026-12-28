module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Synchronize

/-! Close-cluster enlargement in `heated/local.md` (2)–(3). A branch
is selected only after the common dyadic recurrence has been applied to
the covariance. The product of truncated distances bounds the number of
enlargements independently of the outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Heat.Dyadic

/-- `p` is the product of truncated pair distances and `v` already
includes the nearest-neighbor factors. Each nonterminal configuration has
a dyadic enlargement whose finitely many initial samples are new admissible
configurations. `K` pays the comparison of nearest-neighbor factors and
the price of the two polynomials. -/
structure Cluster {X : Type*} (p v : X → ℝ) (ready : X → Prop)
    (S α D K E : ℝ) : Prop where
  distance : ∀ x, S ^ (-D) ≤ p x ∧ p x ≤ 1
  expand : ∀ x, ¬ready x → ∃ (r s : List ℝ) (f g : ℕ → ℝ) (q A B C : ℝ)
    (n : ℕ) (z : ℕ → X), Stable r ∧ Stable s ∧ q ∈ Set.Ico (0 : ℝ) 1 ∧
      Remainder r f A q ∧ Remainder s g B q ∧ 0 ≤ C ∧ price (r ++ s) * C ≤ K ∧
      (price s * A + price r * B)/(1-q) ≤ E ∧ |v x| ≤ |f n - g n| ∧
      ∀ j ≤ r.length + s.length, p x * S ^ α ≤ p (z j) ∧ |f j - g j| ≤ C * |v (z j)|

namespace Cluster

variable {X : Type*} {p v : X → ℝ} {ready : X → Prop} {S α D K E : ℝ}

/-- All children increase the distance product, including the one
which controls the largest weighted response. -/
theorem next (h : Cluster p v ready S α D K E) {x : X} (hx : ¬ready x) :
    ∃ y, p x * S ^ α ≤ p y ∧ |v x| ≤ K * |v y| + E := by
  obtain ⟨r, s, f, g, q, A, B, C, n, z, hr, hs, hq, hf, hg, hc, hk, he, hv, hz⟩ :=
    h.expand x hx
  let m := r.length + s.length
  obtain ⟨j, hj, hmax⟩ := (Finset.range (m+1)).exists_max_image (fun i => |v (z i)|)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  refine ⟨z j, (hz j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1, hv.trans ?_⟩
  have h₀ (i : ℕ) (hi : i ≤ m) : |f i - g i| ≤ C * |v (z j)| :=
    (hz i hi).2.trans (mul_le_mul_of_nonneg_left (hmax i
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))) hc)
  refine (difference_bound hr hs hq hf hg h₀ n).trans (add_le_add ?_ he)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)

private theorem reach (h : Cluster p v ready S α D K E) (hS : 1 < S)
    (hK : 1 ≤ K) (hE : 0 ≤ E) (N : ℕ) (x : X) (hx : 1 < p x * (S ^ α)^N) :
    ∃ y, ready y ∧ |v x| ≤ K^N * (|v y| + (N : ℝ)*E) := by
  induction N generalizing x with
  | zero =>
    rw [pow_zero, mul_one] at hx
    exact (hx.not_ge (h.distance x).2).elim
  | succ N ih =>
    by_cases hb : ready x
    · exact ⟨x, hb, (le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hK))⟩
    obtain ⟨y, hy, hv⟩ := h.next hb
    rw [pow_succ', ← mul_assoc] at hx
    have hp := zero_lt_one.trans hS
    obtain ⟨z, hz, he⟩ := ih y (hx.trans_le (mul_le_mul_of_nonneg_right hy (by positivity)))
    refine ⟨z, hz, hv.trans ((add_le_add (mul_le_mul_of_nonneg_left he
      (zero_le_one.trans hK)) le_rfl).trans ?_)⟩
    rw [← mul_assoc, ← pow_succ', Nat.cast_succ]
    linarith only [le_mul_of_one_le_left hE (one_le_pow₀ hK (n := N+1))]

/-- Any integer above `D / α` works, uniformly over the outer radius
and all the initial shapes. -/
theorem terminal (h : Cluster p v ready S α D K E) (hS : 1 < S)
    (hK : 1 ≤ K) (hE : 0 ≤ E) {N : ℕ} (hN : D < α * N) (x : X) :
    ∃ y, ready y ∧ |v x| ≤ K^N * (|v y| + (N : ℝ)*E) := by
  have hp := zero_lt_one.trans hS
  refine h.reach hS hK hE N x ?_
  have ht := Real.one_lt_rpow hS (show 0 < -D + α * ↑N by linarith)
  rw [Real.rpow_add hp, Real.rpow_mul_natCast hp.le] at ht
  exact ht.trans_le (mul_le_mul_of_nonneg_right (h.distance x).1 (by positivity))

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
