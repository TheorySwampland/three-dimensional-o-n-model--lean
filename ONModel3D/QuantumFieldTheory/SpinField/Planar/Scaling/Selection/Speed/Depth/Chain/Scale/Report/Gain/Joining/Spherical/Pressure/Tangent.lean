module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Prefix

/-! The two-ended solve supplies data only until the stopping level.
The complete affine-source trajectory extends its tangent uniquely. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical

variable {V : ℕ → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    {b d σ N r C L H ε u ρ : ℝ} {m j : ℕ}

open Reference.Intermediate (stop)
variable {a : Schedule} {s : ∀ j, State (V j)}

namespace Tower

variable (w : Tower V m r C L) (z : State (V 0))

def evolve : ∀ j, State (V j)
  | 0 => z
  | j+1 => (evolve j).next (w.T j) (w.D j)

theorem runs : w.Runs (w.evolve z) := fun _ _ => rfl

theorem base {B : ∀ j, V j} (h₀ : z.B = B 0)
    (h : ∀ j < m, B (j+1) = w.T j (B j)) (hj : j ≤ m) :
    (w.evolve z j).B = B j := by
  induction j with
  | zero => exact h₀
  | succ i ih =>
    rw [evolve,State.next,h i hj,ih (Nat.le_of_succ_le hj)]

theorem source {y : ∀ j, V j} (h₀ : z.y = y 0)
    (h : ∀ j < m, y (j+1) = w.D j 0 (y j)) (hj : j ≤ m) :
    (w.evolve z j).y = y j := by
  induction j with
  | zero => exact h₀
  | succ i ih =>
    rw [evolve,State.next,h i hj,ih (Nat.le_of_succ_le hj)]

theorem tangent {B v : ∀ j, V j} {k : ℕ} (hk : k ≤ m)
    (hb : ∀ j ≤ m, (w.evolve z j).B = B j)
    (h₀ : z.v = v 0) (h : ∀ j < k, v (j+1) = w.D j (B j) (v j))
    (hj : j ≤ k) : (w.evolve z j).v = v j := by
  induction j with
  | zero => exact h₀
  | succ i ih =>
    rw [evolve,State.next,h i hj,hb i ((Nat.le_of_succ_le hj).trans hk),ih (Nat.le_of_succ_le hj)]

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
