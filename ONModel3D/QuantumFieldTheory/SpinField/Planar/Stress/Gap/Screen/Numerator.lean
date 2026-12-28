module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Numerator

/-!
# Reinforcing a transverse response with one small longitudinal field

For a nonzero initial field the unnormalized two-point function is
still increasing along every nonnegative ray. A bound on the change
of the partition function controls the loss after normalization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Numerator

open Susceptibility Susceptibility.Ray LeeYang
open Stiffness.Slab (act_eq profile continuous_act)
open FixedCenter.Large.Projection (ev_mul ev_X)
open FixedCenter.Large.Radial (positive_X)

variable {V E : Type} [Fintype V] [Fintype E] (u v : E → V)
    {J : E → ℝ} {H w : V → ℝ}

theorem marked (hJ : 0 ≤ J) (hH : 0 ≤ H) (hw : 0 ≤ w) (x y : V) :
    0 ≤ mean (action u v J H) (fun σ => transverse x y σ * projection w 0 σ) := by
  have hp : 0 ≤ profile (N := 2) 0 H := fun z _ => ite_nonneg (hH z) le_rfl
  have h := Mark.expect_nonneg (u := u) (v := v) hJ hp
    (((positive_X (x,1)).mul (positive_X (y,1))).mul (Mark.positive_leg 0 hw))
  rw [Mark.expect_apply] at h
  rw [action, act_eq]
  refine h.trans_eq (congrArg _ (funext fun σ => ?_))
  rw [ev_mul, ev_mul, ev_X, ev_X, Mark.ev_leg]
  rfl

theorem add_action (J : E → ℝ) (H w : V → ℝ) (t : ℝ) :
    action u v J (H + t • w) = fun σ => action u v J H σ + t * projection w 0 σ := by
  funext σ
  simp [action, Stiffness.Slab.act, projection, Finset.mul_sum, add_mul,
    Finset.sum_add_distrib, mul_assoc, add_assoc]

theorem along (J : E → ℝ) (H w : V → ℝ) (x y : V) (t : ℝ) :
    HasDerivAt (fun s => numerator u v J (H + s • w) x y)
      (mean (action u v J (H + t • w)) (fun σ => transverse x y σ * projection w 0 σ) *
        Z u v J (H + t • w)) t := by
  have hc : Continuous (action u v J H) := continuous_act _ _ _ _ _
  have hz := Z_pos u v J (H + t • w)
  unfold Z at hz
  rw [mean, Z, div_mul_cancel₀ _ hz.ne']
  simp only [numerator, add_action]
  simpa only [ContinuousMap.coe_mk, Real.exp_add, mul_assoc, mul_left_comm, mul_comm] using
    Laplace.hasDerivAt_integral (prior V 2)
      ⟨fun σ => transverse x y σ * Real.exp (action u v J H σ),
        (continuous_transverse x y).mul hc.rexp⟩
      ⟨projection w 0, continuous_projection _ _⟩ t

theorem mono (hJ : 0 ≤ J) (hH : 0 ≤ H) (hw : 0 ≤ w) (x y : V) :
    numerator u v J H x y ≤ numerator u v J (H + w) x y := by
  have hd := along u v J H w x y
  have hm : MonotoneOn (fun s : ℝ => numerator u v J (H + s • w) x y) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hd s).deriv]
    exact mul_nonneg (marked u v hJ (add_nonneg hH
      (fun z => mul_nonneg (interior_subset hs).1 (hw z))) hw x y) (Z_pos u v _ _).le
  simpa only [zero_smul, one_smul, add_zero] using
    hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one

end Numerator

variable {Ω : Finset Site} {E : Type} [Fintype E] (x y : E → ↥Ω)
    {L : E → ℝ} {H G u : Site → ℝ} {C : ℝ}

open Twist (graphWeight)
open Susceptibility

theorem Dose.K_mul_Z (hL : 0 ≤ L) (hH : 0 ≤ H) (h : H ≤ G) (i j : ↥Ω) :
    Dose.K (graphWeight x y L) H i j * Dose.Z (graphWeight x y L) H ≤
      Dose.K (graphWeight x y L) G i j * Dose.Z (graphWeight x y L) G := by
  have ht := Numerator.mono x y hL (H := fun z => H z.val) (w := fun z => G z.val - H z.val)
    (fun z => hH z.val) (fun z => sub_nonneg.mpr (h z.val)) i j
  rw [show (fun z : ↥Ω => H z.val) + (fun z => G z.val - H z.val) =
    fun z => G z.val by ext; simp, Ray.numerator_eq, Ray.numerator_eq] at ht
  rw [Dose.K_eq, Dose.K_eq, Dose.Z_eq, Dose.Z_eq]
  exact ht

theorem Dose.K_replace (hL : 0 ≤ L) (hH : 0 ≤ H) (hG : 0 ≤ G)
    {H' : Site → ℝ} (h : H ≤ H') (hg : G ≤ H')
    (hz : Dose.Z (graphWeight x y L) H' ≤ C * Dose.Z (graphWeight x y L) H)
    (i j : ↥Ω) :
    Dose.K (graphWeight x y L) H i j ≤ C * Dose.K (graphWeight x y L) G i j := by
  apply le_of_mul_le_mul_right _ (Dose.Z_pos x y L H)
  refine (Dose.K_mul_Z x y hL hH h i j).trans ?_
  have h₁ := Dose.K_anti x y hL hG hg i j
  exact (mul_le_mul h₁ hz (Dose.Z_pos x y L H').le
    (Dose.K_nonneg x y hL G i j)).trans_eq (by ring)

theorem Positive.U_replace (hL : 0 ≤ L) (hH : 0 ≤ H) (hG : 0 ≤ G) (hu : 0 ≤ u)
    {H' : Site → ℝ} (h : H ≤ H') (hg : G ≤ H')
    (hz : Dose.Z (graphWeight x y L) H' ≤ C * Dose.Z (graphWeight x y L) H)
    (i : ↥Ω) :
    Positive.U (graphWeight x y L) H u i ≤ C * Positive.U (graphWeight x y L) G u i := by
  unfold Positive.U
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (Dose.K_replace x y hL hH hG h hg hz i j) (hu _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
