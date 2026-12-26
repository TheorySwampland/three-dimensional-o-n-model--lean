module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Pair.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Fit.Interior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Passage
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Link

/-! The odd pair estimate at the innermost scale. Both orders of the
two positive legs are tested on the same sufficiently fine mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter Replica
open Collision.Ring (Stack factor)

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Δ C M T η H ε B u : ℝ} {S : Stack}

/-- The exterior words can vary with the mesh. The link constant is
independent of the stack and of the distance to the exterior. -/
theorem ReadyAt.pair (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hB : H ≤ B)
    (hu : 0 < u) (hε : 16 * u ≤ ε) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {p q v : Site},
      Target n H B d P N → Near n u p q v →
      |tripleAt S ν z n Γ B P N u p q v| ≤
        256 * (|singleAt S ν z n Γ B P N p| + |singleAt S ν z n Γ B P N q|) +
        3 * price d T * (Γ.rate ε / Γ.rate u) := by
  filter_upwards [h.neutral d hB hu, h.excess d hB hu, link_bound_at h.control hu]
    with n hn he hl P N p q v ht ha
  have hm {x y : Site} (hx : Near n u x y v) :
      mixedAt S ν z n Γ B P N u x y v ≤ 256 * |singleAt S ν z n Γ B P N y| +
        price d T * (Γ.rate ε / Γ.rate u) := by
    refine mixed_upper_at h.control.free hu (hl x v hx.first hx.between) ?_
    simpa [Gate.pack] using hn ht (hx.mixed_fit hε) (hx.mixed_reverse hε)
      (by simp) (by simp) rfl
  have hb : Near n u q p v := ⟨hu, ha.second, ha.first, ha.lower, ha.upper⟩
  refine pair_of_mixed_at h.control.free (h.pos.trans_le hB) hu (hm ha) (hm hb) ?_
  simpa [Gate.pack] using he ht (ha.surplus_fit hε) (by simp) (by simp) (by simp)

theorem Ready.pair (h : Ready ν z Δ C M T η H ε S) (d : ℕ) (hB : H ≤ B)
    (hu : 0 < u) (hε : 16 * u ≤ ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : List Site} {p q v : Site},
      Target n H B d P N → Near n u p q v →
      |triple S ν z n Δ B P N u p q v| ≤
        256 * (|single S ν z n Δ B P N p| + |single S ν z n Δ B P N q|) +
        3 * price d T * (factor Δ ε / factor Δ u) :=
  h.general.pair d hB hu hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
