module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Load
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Step.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Access

/-! Uniform bounds for exterior words on a fine mesh. The mesh
threshold depends on the plan and the finite set of radii, and works
for every subcollection and every admissible word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Filter Replica
open Free (Legs)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {z : UnitFn}
    {Γ : Gauge} {Δ C M T η : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ} {R : Finset ℝ}

theorem PlanAt.read_le (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hR : ∀ u ∈ R, 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {d : ℕ},
      Range R b → Front n r D b P N → P.length ≤ d → N.length ≤ d →
      ∀ s : Finset K, |scaled ν z n (fields D z n t) s P N| ≤ Layer.ceiling d T * massAt Γ b P N := by
  filter_upwards [hp.ordered h hc, hp.access h hR] with n ho ha b P N d hb hf hP hN s
  exact abs_scaled_le_at (ho.1.read_le h.free ho.2 (ha hb hf) hP hN s)

theorem PlanAt.step (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hR : ∀ u ∈ R, 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {d : ℕ},
      Range R b → Front n r D b P N → P.length ≤ d → N.length ≤ d →
      ∀ {s : Finset K} {j : K}, j ∉ s →
      |scaled ν z n (fields D z n t) (insert j s) P N -
        (scaled ν z n (fields D z n t) s P N +
          t j * (D j).sum n (marked ν z n (fields D z n t) s P N))| ≤
        Layer.penalty d T * (cost M t j)^2 * massAt Γ b P N := by
  filter_upwards [hp.ordered h hc, hp.access h hR] with n ho ha b P N d hb hf hP hN s j hj
  rw [← scaled_advance, scaled, ← mul_sub]
  exact abs_scaled_le_at (ho.1.step h.free ho.2 (ha hb hf) hP hN hj)

theorem Plan.read_le (hp : Plan Δ C M T η r D t) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : Capacity ν z Δ C M)
    (hR : ∀ u ∈ R, 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ {b : Site → ℝ} {P N : Legs} {d : ℕ},
      Range R b → Front n r D b P N → P.length ≤ d → N.length ≤ d →
      ∀ s : Finset K, |scaled ν z n (fields D z n t) s P N| ≤ Layer.ceiling d T * mass Δ b P N :=
  hp.general.read_le (h.control hg) hc.general hR

theorem Plan.step (hp : Plan Δ C M T η r D t) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : Capacity ν z Δ C M)
    (hR : ∀ u ∈ R, 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ {b : Site → ℝ} {P N : Legs} {d : ℕ},
      Range R b → Front n r D b P N → P.length ≤ d → N.length ≤ d →
      ∀ {s : Finset K} {j : K}, j ∉ s →
      |scaled ν z n (fields D z n t) (insert j s) P N -
        (scaled ν z n (fields D z n t) s P N +
          t j * (D j).sum n (marked ν z n (fields D z n t) s P N))| ≤
        Layer.penalty d T * (cost M t j)^2 * mass Δ b P N :=
  hp.general.step (h.control hg) hc.general hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
