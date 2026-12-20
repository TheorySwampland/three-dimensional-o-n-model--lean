module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! Product Lorentz cones in the zero auxiliary coordinate,
continuity/cone-heat.md, lines 7–26, 51 and 89, and
continuity/cone-source.md, lines 18–21 and 67–83. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

abbrev Axis (I : Type*) (N : ℕ+) := Option (I × Fin N)

def future (I : Type*) {N : ℕ+} (a : Fin N) : Set (Axis I N → ℝ) :=
  {x | x none = 0 ∧ ∀ i : I, 0 < x (some (i,a)) ∧
    (∑ j ∈ Finset.univ.erase a, (x (some (i,j)))^2) < (x (some (i,a)))^2}

def causal (I : Type*) {N : ℕ+} (a : Fin N) : Set (Axis I N → ℝ) :=
  {x | x none = 0 ∧ ∀ i : I, 0 ≤ x (some (i,a)) ∧
    (∑ j ∈ Finset.univ.erase a, (x (some (i,j)))^2) ≤ (x (some (i,a)))^2}

variable {I : Type*} {N : ℕ+} {a : Fin N} {x y : Axis I N → ℝ} {t : ℝ}

theorem future_causal (hx : x ∈ future I a) : x ∈ causal I a :=
  ⟨hx.1, fun i => ⟨(hx.2 i).1.le, (hx.2 i).2.le⟩⟩

theorem future_smul (hx : x ∈ future I a) (ht : 0 < t) :
    t • x ∈ future I a := by
  refine ⟨by simp [hx.1], fun i => ⟨mul_pos ht (hx.2 i).1, ?_⟩⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_lt_mul_of_pos_left (hx.2 i).2 (sq_pos_of_pos ht)

theorem causal_add_future (hx : x ∈ causal I a) (hy : y ∈ future I a) :
    x+y ∈ future I a := by
  refine ⟨by simp [hx.1, hy.1], fun i => ⟨add_pos_of_nonneg_of_pos (hx.2 i).1 (hy.2 i).1, ?_⟩⟩
  have hxy : (∑ j ∈ Finset.univ.erase a, x (some (i,j)) * y (some (i,j))) ≤
      x (some (i,a)) * y (some (i,a)) :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ (fun j => x (some (i,j))) (fun j => y (some (i,j)))).trans
      (mul_le_mul (Real.sqrt_le_iff.mpr (hx.2 i))
        (Real.sqrt_le_iff.mpr ((future_causal hy).2 i)) (Real.sqrt_nonneg _) (hx.2 i).1)
  simp only [Pi.add_apply, add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_lt_add_of_le_of_lt
    (add_le_add (hx.2 i).2 (mul_le_mul_of_nonneg_left hxy zero_le_two)) (hy.2 i).2

theorem future_add (hx : x ∈ future I a) (hy : y ∈ future I a) : x+y ∈ future I a :=
  causal_add_future (future_causal hx) hy

theorem convex_future (I : Type*) {N : ℕ+} (a : Fin N) : Convex ℝ (future I a) :=
  convex_iff_forall_pos.mpr fun _ hx _ hy _ _ ha hb _ =>
    future_add (future_smul hx ha) (future_smul hy hb)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
