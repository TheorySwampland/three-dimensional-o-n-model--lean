module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Pin.Response
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Mono
import ONModel3D.StatisticalMechanics.FixedCenter.Pin
import ONModel3D.StatisticalMechanics.LeeYang.Pressure
import Mathlib.Tactic.Ring

/-! Hard pinning on a finite graph. An additive constant in the pinned
exchange energy cancels in the normalized mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle.Pin

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang StatisticalMechanics.Stiffness.Slab
open StatisticalMechanics.LayerBridge.Capacity (exchange)
open StatisticalMechanics.FixedCenter (poleSpin_apply)
open scoped Topology

variable {V E K P L : Type} [Fintype V] [Fintype E] [Fintype K] [Fintype P] [Fintype L]
  {u v : E → V} {J : E → ℝ} {a b : V → ℝ}
  {u' v' : L → K} {J' : L → ℝ} {w : K → ℝ} {C : ℝ}

/-- Add a common longitudinal source on the vertices which are to be pinned. -/
def increase (e : K ⊕ P ≃ V) (a : V → ℝ) (t : ℝ) (x : V) : ℝ :=
  a x + t * Sum.elim (fun _ => 0) (fun _ => 1) (e.symm x)

private theorem projection_pinned (e : K ⊕ P ≃ V) (h : V → ℝ)
    (σ : K → Spin 2) (i : Fin (2 : ℕ+)) :
    projection h i (pinned e 0 σ) =
      projection (fun k => h (e (.inl k))) i σ +
        ∑ p, h (e (.inr p)) * (FixedCenter.poleSpin (N := 2) 0).val i := by
  rw [projection, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [pinned, joinSpins_left, joinSpins_right, projection]

private theorem response_pinned (e : K ⊕ P ≃ V) (hb : ∀ p, b (e (.inr p)) = 0)
    (σ : K → Spin 2) :
    response b (pinned e 0 σ) = response (fun k => b (e (.inl k))) σ := by
  simp only [response, projection_pinned, hb, zero_mul, Finset.sum_const_zero, add_zero]

private theorem act_pinned (e : K ⊕ P ≃ V) (ha : ∀ k, a (e (.inl k)) = 0)
    (hb : ∀ p, b (e (.inr p)) = 0)
    (hE : ∀ σ : K → Spin 2, exchange u v J (pinned e 0 σ) =
      exchange u' v' J' σ + projection w 0 σ + C) (σ : K → Spin 2) :
    act 0 u v J (a + b) (pinned e 0 σ) =
      act 0 u' v' J' (w + fun k => b (e (.inl k))) σ + (C + ∑ p, a (e (.inr p))) := by
  rw [act, hE, projection_pinned, act]
  simp only [projection, Pi.add_apply, ha, hb, zero_add, add_zero, poleSpin_apply,
    mul_one, add_mul, Finset.sum_add_distrib]
  ring

/-- As the first source diverges, the surviving graph acquires the field created
by its neighbours in the pinned region. No disjointness of this new field and
the second source is required. -/
theorem tendsto_cross (e : K ⊕ P ≃ V) (ha : ∀ k, a (e (.inl k)) = 0)
    (hb : ∀ p, b (e (.inr p)) = 0)
    (hE : ∀ σ : K → Spin 2, exchange u v J (pinned e 0 σ) =
      exchange u' v' J' σ + projection w 0 σ + C) :
    Tendsto (fun t => cross u v J (increase e a t) b) atTop
      (𝓝 (cross u' v' J' w fun k => b (e (.inl k)))) := by
  have hlim := tendsto_pinned e 0 (continuous_act (N := 2) 0 u v J (a + b))
    (continuous_response b)
  have hh (t : ℝ) : increase e a t + b =
      fun x => (a + b) x + t * Sum.elim (fun _ => 0) (fun _ => 1) (e.symm x) := by
    funext x
    exact add_right_comm (a x) _ (b x)
  simp only [cross_eq_mean, hh, act_pin]
  refine hlim.trans_eq (congrArg nhds ?_)
  rw [pinnedMean]
  simp only [response_pinned e hb, act_pinned e ha hb hE]
  exact mean_add_const (act (N := 2) 0 u' v' J' (w + fun k => b (e (.inl k))))
    (response (fun k => b (e (.inl k)))) (C + ∑ p, a (e (.inr p)))

/-- Replacing one source by aligned fixed spins increases the cross response. -/
theorem cross_le_pinned (e : K ⊕ P ≃ V) (hJ : 0 ≤ J) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpa : ∀ k, a (e (.inl k)) = 0) (hpb : ∀ p, b (e (.inr p)) = 0)
    (hE : ∀ σ : K → Spin 2, exchange u v J (pinned e 0 σ) =
      exchange u' v' J' σ + projection w 0 σ + C) :
    cross u v J a b ≤ cross u' v' J' w (fun k => b (e (.inl k))) := by
  refine ge_of_tendsto (tendsto_cross e hpa hpb hE) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine cross_mono u v hJ le_rfl ha hb ?_ le_rfl ?_
  · intro x
    apply le_add_of_nonneg_right
    apply mul_nonneg ht
    cases e.symm x <;> simp
  · intro x
    obtain ⟨k | p, rfl⟩ := e.surjective x
    · simp [increase, hpa]
    · rw [hpb, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle.Pin
end
