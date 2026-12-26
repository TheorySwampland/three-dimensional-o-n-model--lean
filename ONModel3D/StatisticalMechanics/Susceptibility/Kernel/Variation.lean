module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pair
public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Transverse

/-! A rotation of the two unused coordinates costs only the current crossing
the cut. The transverse product bound controls this current by the product
of the endpoint sums, as in response/overlap.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open LeeYang
open LayerBridge.Capacity (Changes turn current continuous_current hasDerivAt_turn_coord variation)
open ExternalField.Decay (continuous_coord generator_apply)
open Stiffness.Slab (act kernel profile)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {i j k : Fin N} {u v : E → V} {J : E → ℝ} {f r : V → ℝ} {a b : V}

theorem transverse_action (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Changes j k r (act i u v J f) (fun σ => -current u v J j k r σ) := by
  rw [Stiffness.Slab.act_eq]
  have h := ExternalField.Decay.changes_graphAction (u := u) (v := v) (J := J)
    (w := profile i f) (A := 0) (f := r) hjk (Stiffness.Slab.profile_free hij) (fun _ => rfl)
  simpa only [ExternalField.Decay.torque, Stiffness.Slab.profile_free hik, Pi.zero_apply,
    mul_zero, zero_mul, sub_zero, Finset.sum_const_zero, add_zero] using h

omit [Fintype V] in
theorem transverse_reading (hjk : j ≠ k) (ha : r a = 1) (hb : r b = 0) :
    Changes j k r (fun σ => (σ a).val k * (σ b).val j)
      (fun σ => (σ a).val j * (σ b).val j) := by
  intro t σ
  refine ((hasDerivAt_turn_coord j k k r t σ a).mul
    (hasDerivAt_turn_coord j k j r t σ b)).congr_deriv ?_
  rw [generator_apply hjk, ha, hb]
  simp

/-- Two readings joined to the ordered pair of endpoints of an edge. -/
def marked (H : (V → Spin N) → ℝ) (j k : Fin N) (a b x y : V) : ℝ :=
  mean H fun σ => (σ a).val k * (σ x).val k * ((σ b).val j * (σ y).val j)

theorem transverse_ward (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : r a = 1) (hb : r b = 0) :
    kernel i j u v J f a b = ∑ e, J e * (r (u e) - r (v e)) *
      (marked (act i u v J f) j k a b (u e) (v e) -
        marked (act i u v J f) j k a b (v e) (u e)) := by

  let c (e : E) := J e * (r (u e) - r (v e))
  let F (x y : V) (σ : V → Spin N) :=
    (σ a).val k * (σ x).val k * ((σ b).val j * (σ y).val j)
  have hc (x y : V) : Continuous (F x y) :=
    ((continuous_coord a k).mul (continuous_coord x k)).mul
      ((continuous_coord b j).mul (continuous_coord y j))
  have hH := Stiffness.Slab.continuous_act i u v J f
  have ht := variation (D := fun σ => -current u v J j k r σ)
    (F := fun σ => (σ a).val k * (σ b).val j)
    (G := fun σ => (σ a).val j * (σ b).val j)
    hH (continuous_current u v J j k r).neg
    ((continuous_coord a k).mul (continuous_coord b j))
    ((continuous_coord a j).mul (continuous_coord b j))
    (transverse_action hij hik hjk) (transverse_reading hjk ha hb)
  have he (σ : V → Spin N) :
      (σ a).val k * (σ b).val j * -current u v J j k r σ =
        ∑ e, (-c e * F (u e) (v e) σ + c e * F (v e) (u e) σ) := by
    rw [ExternalField.Decay.current_eq hjk, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by unfold c F; ring
  simp only [he] at ht
  refine ht.trans ?_
  rw [ExternalField.Decay.mean_combine hH (fun e => -c e) c
    (fun e => F (u e) (v e)) (fun e => F (v e) (u e))
    (fun _ => hc _ _) (fun _ => hc _ _), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold marked F c
  ring

theorem graph_cut [DecidableEq V] (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (u v : E → V) (hJ : ∀ e, 0 ≤ J e) (hf : 0 ≤ f)
    (hr : ∀ x, r x ∈ Set.Icc (0 : ℝ) 1) (ha : r a = 1) (hb : r b = 0)
    (D : Finset E) (hd : ∀ e, r (u e) ≠ r (v e) → e ∈ D) :
    let Q := kernel i j u v J f
    Q a b ≤ ∑ e ∈ D, J e * ((Q a (u e) + Q a (v e)) * (Q b (u e) + Q b (v e))) := by
  intro Q
  let W := marked (act i u v J f) j k a b
  let X (e : E) := J e * (r (u e) - r (v e)) * (W (u e) (v e) - W (v e) (u e))
  have he : Q a b = ∑ e ∈ D, X e := by
    refine (transverse_ward hij hik hjk ha hb).trans (Finset.sum_subset (Finset.subset_univ D)
      (f := X) fun e _ h => ?_).symm
    have hc := not_not.mp (not_imp_not.mpr (hd e) h)
    simp [X, hc]
  rw [he]
  refine Finset.sum_le_sum fun e _ => ?_
  let P := (Q a (u e) + Q a (v e)) * (Q b (u e) + Q b (v e))
  have hu : W (u e) (v e) ∈ Set.Icc 0 P := Mark.product_slab hij hik hjk u v hJ hf a _ b _
  have hv : W (v e) (u e) ∈ Set.Icc 0 P := by
    unfold P
    rw [add_comm (Q a _), add_comm (Q b _)]
    exact Mark.product_slab hij hik hjk u v hJ hf a _ b _
  have hw : |W (u e) (v e) - W (v e) (u e)| ≤ P := by
    rw [abs_le]
    constructor <;> linarith only [hu.1, hu.2, hv.1, hv.2]
  have hm : |r (u e) - r (v e)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [(hr (u e)).1, (hr (u e)).2, (hr (v e)).1, (hr (v e)).2]
  refine (le_abs_self (X e)).trans ?_
  unfold X
  rw [abs_mul, abs_mul, abs_of_nonneg (hJ e), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hm).trans hw) (hJ e)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end
