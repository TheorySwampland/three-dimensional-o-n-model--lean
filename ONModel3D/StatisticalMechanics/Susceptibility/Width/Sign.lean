module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Basic
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! Lower bound at a single bond. Remove the contribution of the free
component on that bond. The sign correlation remains nonnegative because
the remaining part of the bond does not see this component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Width

open Finset MeasureTheory LeeYang
open ExternalField.Decay (graphAction continuous_coord abs_coord_le integral_pair_nonneg)
open FixedCenter.Large.Sign (flip flip_other)
open scoped InnerProductSpace

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

def edge (d : E) (σ : V → Spin N) : ℝ :=
  (σ (A.u d)).val A.j * (σ (A.v d)).val A.j

omit [Fintype V] in
theorem continuous_edge (d : E) : Continuous (edge A d) :=
  (continuous_coord _ _).mul (continuous_coord _ _)

omit [Fintype V] in
theorem edge_le (d : E) (σ : V → Spin N) : edge A d σ ≤ 1 := by
  refine (le_abs_self _).trans ?_
  rw [edge, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_coord_le _ _ _)).trans (abs_coord_le _ _ _)

/-- Weight of the coordinates complementary to the free component. -/
def rest (d : E) (σ : V → Spin N) : ℝ :=
  A.J d * ∑ c ∈ univ.erase A.j, (σ (A.u d)).val c * (σ (A.v d)).val c

omit [Fintype V] in
theorem continuous_rest (d : E) : Continuous (rest A d) :=
  continuous_const.mul (continuous_finsetSum _ fun c _ =>
    (continuous_coord _ c).mul (continuous_coord _ c))

omit [Fintype V] in
theorem rest_flip (d : E) (ε : V → ℤˣ) (σ : V → Spin N) :
    rest A d (flip A.j ε σ) = rest A d σ := by
  refine congrArg (A.J d * ·) (sum_congr rfl fun c hc => ?_)
  rw [flip_other _ _ _ (ne_of_mem_erase hc), flip_other _ _ _ (ne_of_mem_erase hc)]

theorem action_drop [DecidableEq E] (f : V → ℝ) (d : E) (σ : V → Spin N) :
    A.action f σ - A.J d * edge A d σ =
      rest A d σ + graphAction A.u A.v (fun e => if e = d then 0 else A.J e)
        (A.w + Stiffness.Slab.profile A.i f) 0 σ := by
  have he : A.J d * ⟪(σ (A.u d)).val, (σ (A.v d)).val⟫_ℝ =
      A.J d * edge A d σ + rest A d σ := by
    have hr (x y : SpinSpace N) : ⟪x, y⟫_ℝ = ∑ c, x c * y c := by simp [PiLp.inner_apply, mul_comm]
    rw [hr, ← add_sum_erase _ _ (mem_univ A.j), mul_add]
    rfl
  have ht : LayerBridge.Capacity.exchange A.u A.v (fun e => if e = d then 0 else A.J e) σ =
      ∑ e ∈ univ.erase d, A.J e * ⟪(σ (A.u e)).val, (σ (A.v e)).val⟫_ℝ := by
    rw [LayerBridge.Capacity.exchange, ← add_sum_erase _ _ (mem_univ d), ite_eq_left rfl,
      zero_mul, zero_add]
    exact sum_congr rfl fun e h => by rw [ite_eq_right (ne_of_mem_erase h)]
  rw [Frame.action, graphAction, graphAction, ht, LayerBridge.Capacity.exchange,
    ← add_sum_erase _ _ (mem_univ d), he]
  ring

theorem dropped_nonneg (f : V → ℝ) (d : E) :
    0 ≤ mean (A.action f) (fun σ => edge A d σ * Real.exp (-(A.J d * edge A d σ))) := by
  classical
  let J (e : E) := if e = d then 0 else A.J e
  have hJ (e : E) : 0 ≤ J e := ite_nonneg le_rfl (A.ferro _)
  have h := integral_pair_nonneg (u := A.u) (v := A.v) hJ (Probe.free A f)
    (A := 0) (fun _ => rfl) (A.u d) (A.v d) (φ := fun σ => Real.exp (rest A d σ))
    (continuous_rest A d).rexp (fun ε σ => congrArg _ (rest_flip A d ε σ))
    (fun _ => (Real.exp_pos _).le)
  refine div_nonneg (h.trans_eq ?_) (LeeYang.partition_pos (Probe.continuous_action A f)).le
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change Real.exp (rest A d σ) * edge A d σ * Real.exp _ =
    edge A d σ * Real.exp (-(A.J d * edge A d σ)) * Real.exp (A.action f σ)
  rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add,
    ← action_drop, add_comm (-(A.J d * edge A d σ)), sub_eq_add_neg]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Width
end
