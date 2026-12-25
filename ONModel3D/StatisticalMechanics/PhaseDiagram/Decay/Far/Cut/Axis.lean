module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Axis
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic

/-! An observable which does not see the components along an axis leaves the open path
between two legs on this axis, arrival/project.md (3) and arrival/remote.md (4). The legs
read the graph with the radii reduced by the path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Cut

open MeasureTheory Function FixedCenter.Large.Wick Stiffness Stiffness.Predict
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ} {h : V → SpinSpace N}
  {F : (V → SpinSpace N) → ℝ} {e : SpinSpace N}

/-- The observable does not see the components of the spins along one axis. -/
def IsBlind (e : SpinSpace N) (F : (V → SpinSpace N) → ℝ) : Prop :=
  ∀ (y : V → SpinSpace N) (x : V) (t : ℝ), F (update y x (y x + t • e)) = F y

/-- The derivative in the spin at one site. -/
def slope (F : (V → SpinSpace N) → ℝ) (x : V) (y : V → SpinSpace N) : SpinSpace N →L[ℝ] ℝ :=
  (fderiv ℝ F y).comp (ContinuousLinearMap.pi fun z =>
    if z = x then ContinuousLinearMap.id ℝ (SpinSpace N) else 0)

theorem hasFDerivAt_slope (hF : ContDiff ℝ 1 F) (x : V) (y : V → SpinSpace N) :
    HasFDerivAt (fun z => F (update y x z)) (slope F x y) (y x) := by
  have h1 : HasFDerivAt F (fderiv ℝ F y) (update y x (y x)) := by
    rw [update_eq_self]
    exact (hF.differentiable one_ne_zero y).hasFDerivAt
  exact h1.comp (y x) (hasFDerivAt_pi.mpr fun z => hasFDerivAt_update_apply y x z (y x))

theorem continuous_slope (hF : ContDiff ℝ 1 F) (x : V) : Continuous (slope F x) :=
  (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const

theorem slope_axis (hF : ContDiff ℝ 1 F) (hb : IsBlind e F) (x : V) (y : V → SpinSpace N) :
    slope F x y e = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => y x + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add (y x)
  have h2 : HasFDerivAt (fun z => F (update y x z)) (slope F x y) (y x + (0:ℝ) • e) := by
    simpa using hasFDerivAt_slope hF x y
  have h3 := h2.comp_hasDerivAt (0:ℝ) h1
  exact h3.unique ((hasDerivAt_const (0:ℝ) (F y)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => hb y x t))

/-- Two legs on a blind axis without field are joined by one open path. -/
theorem shell_axis (hJ : ∀ x y, J x y = J y x) (he : ‖e‖ = 1) (hh : ∀ x, ⟪e, h x⟫_ℝ = 0)
    (hF : ContDiff ℝ 1 F) (hb : IsBlind e F) (a b : V) (r : V → ℝ) :
    shell J h (fun y => ⟪e, y a⟫_ℝ * (⟪e, y b⟫_ℝ * F y)) r =
      path J (Mark.pin (shell J h F) b) a r := by
  have cF := hF.continuous
  have cb : Continuous fun y : V → SpinSpace N => ⟪e, y b⟫_ℝ * F y := (Stiffness.Predict.continuous_spin e b).mul cF
  have hs (a : V) : shell J h (fun y => ⟪e, y a⟫_ℝ * (⟪e, y b⟫_ℝ * F y)) = sweep a fun r =>
      Mark.pin (shell J h F) b a r +
        ∑ x, J a x * shell J h (fun y => ⟪e, y x⟫_ℝ * (⟪e, y b⟫_ℝ * F y)) r := by
    let f' (y : V → SpinSpace N) : SpinSpace N →L[ℝ] ℝ :=
      ⟪e, y b⟫_ℝ • slope F a y + F y • (if b = a then innerSL ℝ e else 0)
    have cf : Continuous f' := ((Stiffness.Predict.continuous_spin e b).smul (continuous_slope hF a)).add
      (cF.smul continuous_const)
    have hd (y : V → SpinSpace N) :
        HasFDerivAt (fun z => ⟪e, update y a z b⟫_ℝ * F (update y a z)) (f' y) (y a) := by
      have h1 : HasFDerivAt (fun z => ⟪e, update y a z b⟫_ℝ)
          (if b = a then innerSL ℝ e else 0) (y a) := by
        by_cases hj : b = a
        · subst hj
          simp only [update_self, ite_true]
          exact (innerSL ℝ e).hasFDerivAt
        · simpa [hj] using hasFDerivAt_const ⟪e, y b⟫_ℝ (y a)
      have h2 := h1.fun_mul (hasFDerivAt_slope hF a y)
      simpa only [update_eq_self] using h2
    rw [shell_leg (h := h) hJ (f := fun y => ⟪e, y b⟫_ℝ * F y) (f' := f') cf a cb hd e]
    refine congrArg (sweep a) (funext fun r => ?_)
    have e1 (y : V → SpinSpace N) : f' y e + ⟪e, y b⟫_ℝ * F y * ⟪e, force J h y a⟫_ℝ =
        (if a = b then 1 else 0) * F y + ∑ x, J a x * (⟪e, y x⟫_ℝ * (⟪e, y b⟫_ℝ * F y)) := by
      rw [inner_force, hh, zero_add, Finset.mul_sum]
      congr 1
      · simp only [f', add_apply, smul_apply, slope_axis hF hb, smul_eq_mul]
        by_cases hj : b = a
        · subst hj
          simp [he]
        · simp [hj, Ne.symm hj]
      · exact Finset.sum_congr rfl fun x _ => by ring
    have hc (x : V) : Continuous fun y : V → SpinSpace N =>
        J a x * (⟪e, y x⟫_ℝ * (⟪e, y b⟫_ℝ * F y)) :=
      continuous_const.mul ((Stiffness.Predict.continuous_spin e x).mul cb)
    simp only [e1]
    rw [shell_add (continuous_const.fun_mul cF) (continuous_finsetSum _ fun x _ => hc x),
      shell_const_mul, shell_sum _ hc]
    simp only [shell_const_mul]
    congr 1
    unfold Mark.pin
    split_ifs <;> simp
  exact congrFun (path_unique (f := fun a => shell J h fun y => ⟪e, y a⟫_ℝ * (⟪e, y b⟫_ℝ * F y))
    (fun a => Mark.continuous_pin (continuous_shell cF) b a)
    (fun a => continuous_shell ((Stiffness.Predict.continuous_spin e a).mul cb)) hs a) r

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Cut
end
