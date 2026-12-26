module

public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Partition
public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Polynomial

/-! Retain the field-free term of the transverse numerator. Differentiation
of the unnormalized integral inserts one nonnegative linear combination
of axial spins, so the first Griffiths inequality gives the sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Ray

open MeasureTheory PhaseDiagram LeeYang
open Stiffness.Slab (act_eq profile continuous_act)
open FixedCenter.Large.Projection (ev_mul ev_X)
open FixedCenter.Large.Radial (positive_X)
open MvPolynomial (X)

variable {V E : Type} [Fintype V] [Fintype E] (u v : E → V)
  {J : E → ℝ} {w : V → ℝ}

def transverse (x y : V) (σ : V → Spin 2) : ℝ := (σ x).val 1 * (σ y).val 1

omit [Fintype V] in
theorem continuous_transverse (x y : V) : Continuous (transverse x y) :=
  (ExternalField.Decay.continuous_coord _ _).mul (ExternalField.Decay.continuous_coord _ _)

theorem marked_nonneg (hJ : ∀ e, 0 ≤ J e) (hw : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 ≤ t)
    (x y : V) :
    0 ≤ mean (action u v J (fun z => t * w z))
      (fun σ => transverse x y σ * projection w 0 σ) := by
  have hp : 0 ≤ profile (N := 2) 0 (fun z => t * w z) :=
    fun z _ => ite_nonneg (mul_nonneg ht (hw z)) le_rfl
  have h := Mark.expect_nonneg (u := u) (v := v) hJ hp
    (((positive_X (x,1)).mul (positive_X (y,1))).mul (Mark.positive_leg 0 hw))
  rw [Mark.expect_apply] at h
  rw [action, act_eq]
  refine le_trans h (le_of_eq (congrArg _ (funext fun σ => ?_)))
  rw [ev_mul, ev_mul, ev_X, ev_X, Mark.ev_leg]
  rfl

def numerator (J : E → ℝ) (w : V → ℝ) (x y : V) :=
  ∫ σ, transverse x y σ * Real.exp (action u v J w σ) ∂prior V 2

theorem numerator_eq (J : E → ℝ) (w : V → ℝ) (x y : V) :
    numerator u v J w x y = T u v J w x y * Z u v J w := by
  change _ = (numerator u v J w x y / Z u v J w) * Z u v J w
  rw [div_mul_cancel₀ _ (Z_pos u v J w).ne']

theorem numerator_deriv (J : E → ℝ) (w : V → ℝ) (x y : V) (t : ℝ) :
    HasDerivAt (fun s => numerator u v J (fun z => s * w z) x y)
      (mean (action u v J (fun z => t * w z)) (fun σ => transverse x y σ * projection w 0 σ) *
        Z u v J (fun z => t * w z)) t := by
  let H := action u v J 0
  have hc : Continuous H := continuous_act _ _ _ _ _
  have hz := Z_pos u v J (fun z => t * w z)
  unfold Z at hz
  rw [mean, Z, div_mul_cancel₀ _ hz.ne']
  simp only [numerator, scale_action]
  simpa only [H, ContinuousMap.coe_mk, Real.exp_add, mul_assoc, mul_left_comm, mul_comm] using
    Laplace.hasDerivAt_integral (prior V 2)
      ⟨fun σ => transverse x y σ * Real.exp (H σ), (continuous_transverse x y).mul hc.rexp⟩
      ⟨projection w 0, continuous_projection _ _⟩ t

theorem numerator_le (hJ : ∀ e, 0 ≤ J e) (hw : ∀ z, 0 ≤ w z) (x y : V) :
    numerator u v J 0 x y ≤ numerator u v J w x y := by
  have hd := numerator_deriv u v J w x y
  have hm : MonotoneOn (fun s => numerator u v J (fun z => s * w z) x y) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hd s).deriv]
    exact mul_nonneg (marked_nonneg u v hJ hw (interior_subset hs).1 x y) (Z_pos u v _ _).le
  have h := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [zero_mul, one_mul] at h
  exact h

theorem T_le (hJ : ∀ e, 0 ≤ J e) (hw : ∀ z, 0 ≤ w z) (x y : V) :
    T u v J 0 x y ≤ Real.exp (total (T u v J 0) w / 2) * T u v J w x y := by
  have h := numerator_le u v hJ hw x y
  rw [numerator_eq, numerator_eq] at h
  apply (mul_le_mul_iff_left₀ (Z_pos u v J 0)).mp
  exact h.trans ((mul_le_mul_of_nonneg_left (Z_le u v hJ hw)
    (T_nonneg u v hJ w x y)).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Ray
end
