module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Step

/-! Read the ordered estimates on the same mesh as each
external word. The finite list of radii fixes the threshold. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision Filter
open Collision.Replica.Free (Legs)
open Collision.Ring (Zone PlanAt Gauge Range Front scaled fields massAt
  abs_scaled_le_at marked cost scaled_advance)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : Path} {z : UnitFn}
    {Γ : Gauge} {Δ C M T η : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ} {R : Finset ℝ}

theorem read_le (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hR : ∀ u ∈ R, 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {d : ℕ},
      Range R b → Front n r D b P N → P.length ≤ d → N.length ≤ d →
      ∀ s : Finset K, |scaled (ν n) z n (fields D z n t) s P N| ≤ Replica.Layer.ceiling d T * massAt Γ b P N := by
  filter_upwards [ordered hp h hc, access hp h hR] with n ho ha b P N d hb hf hP hN s
  exact abs_scaled_le_at (ho.1.read_le_active (h.free n) ho.2 (ha hb hf) hP hN s)

theorem advance (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hR : ∀ u ∈ R, 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {d : ℕ},
      Range R b → Front n r D b P N → P.length ≤ d → N.length ≤ d →
      ∀ {s : Finset K} {j : K}, j ∉ s →
      |scaled (ν n) z n (fields D z n t) (insert j s) P N -
        (scaled (ν n) z n (fields D z n t) s P N +
          t j * (D j).sum n (marked (ν n) z n (fields D z n t) s P N))| ≤
        Replica.Layer.penalty d T * (cost M t j)^2 * massAt Γ b P N := by
  filter_upwards [ordered hp h hc, access hp h hR] with n ho ha b P N d hb hf hP hN s j hj
  rw [← scaled_advance, scaled, ← mul_sub]
  exact abs_scaled_le_at (ho.1.step_active (h.free n) ho.2 (ha hb hf) hP hN hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
