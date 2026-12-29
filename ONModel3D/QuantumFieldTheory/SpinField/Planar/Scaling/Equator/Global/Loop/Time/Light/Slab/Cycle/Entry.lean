module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Path

/-! # Row-sparse insertions in a periodic matrix trace -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Cycle

variable {I : Type*} [DecidableEq I]

/-- A matrix specified by one possible nonzero entry per row. -/
def entry (run : I → I) (value : I → ℂ) : Matrix I I ℂ :=
  fun i j => if run i = j then value i else 0

variable [Fintype I]

theorem entry_mul_apply (run : I → I) (value : I → ℂ) (K : Matrix I I ℂ) (i j : I) :
    (entry run value * K) i j = value i * K (run i) j := by
  simp [entry, Matrix.mul_apply, ite_mul]

/-- A row-sparse insertion changes each unmarked path weight by the listed local ratios. -/
theorem trace_entry {n : ℕ} [NeZero n] (X : ZMod n → Matrix I I ℂ) (K : Matrix I I ℂ)
    (run : ZMod n → I → I) (value : ZMod n → I → ℂ)
    (hX : ∀ t i j, X t i j = if run t i = j then value t i else 0)
    (hK : ∀ i j, K i j ≠ 0) :
    Matrix.trace (word fun t => X t * K) =
      ∑ x : ZMod n → I, (∏ t, K (x t) (x (t+1))) *
        ∏ t, value t (x t) * (K (run t (x t)) (x (t+1)) / K (x t) (x (t+1))) := by
  rw [trace_word]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  have h : X t = entry (run t) (value t) := funext fun i => funext fun j => hX t i j
  rw [h, entry_mul_apply, mul_left_comm (K (x t) (x (t+1))) (value t (x t)),
    ← mul_div_assoc, mul_div_cancel_left₀ _ (hK _ _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Cycle
end
