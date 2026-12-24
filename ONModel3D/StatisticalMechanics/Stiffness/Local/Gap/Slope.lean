module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Mesh
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Grid
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.SuccPred.Fin
import Mathlib.Order.SuccPred.Nat
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! Difference quotients of a function with continuous partial derivatives are
uniformly close to these derivatives on fine grids of the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap

open Filter
open QuantumFieldTheory.SpinField.Critical.AmplitudeGrid (level monotone_level)
open scoped Classical unitInterval Topology

variable {V : Type} [Fintype V]

/-- `D` is the partial derivative of `Φ` in the coordinate `i`. -/
def HasPartial (Φ D : (V → ℝ) → ℝ) (i : V) : Prop :=
  ∀ t, HasDerivAt (fun s => Φ (Function.update t i s)) (D t) (t i)

omit [Fintype V] in
theorem HasPartial.at {Φ D : (V → ℝ) → ℝ} {i : V} (h : HasPartial Φ D i) (t : V → ℝ) (s : ℝ) :
    HasDerivAt (fun r => Φ (Function.update t i r)) (D (Function.update t i s)) s := by
  simpa using h (Function.update t i s)

/-- The point of the cube with the given grid indices. -/
def point (n : ℕ) (u : V → Fin (n + 2)) (i : V) : ℝ := (level n (u i)).val

omit [Fintype V] in
theorem point_apply (n : ℕ) (u : V → Fin (n + 2)) (i : V) :
    point n u i = (u i).val / (n + 1 : ℝ) := rfl

omit [Fintype V] in
theorem point_mem (n : ℕ) (u : V → Fin (n + 2)) (i : V) : point n u i ∈ Set.Icc (0 : ℝ) 1 :=
  (level n (u i)).property

omit [Fintype V] in
theorem point_mono (n : ℕ) : Monotone (point (V := V) n) :=
  fun _ _ h i => monotone_level n (h i)

omit [Fintype V] in
theorem point_up (n : ℕ) {u : V → Fin (n + 2)} {i : V} (h : ¬IsMax (u i)) :
    point n (up i u) = Function.update (point n u) i (point n u i + 1 / (n + 1 : ℝ)) := by
  ext j
  by_cases hj : j = i
  · subst hj
    have hs : ((Order.succ (u j)).val : ℝ) = (u j).val + 1 := by
      have := Order.covBy_iff_add_one_eq.mp (Order.covBy_succ_of_not_isMax h).coe_fin
      exact_mod_cast this.symm
    simp only [point_apply, up, Function.update_self, hs]
    ring
  · simp [point_apply, up, hj]

/-- A difference quotient is the partial derivative at a nearby point. -/
theorem HasPartial.uniform {Φ D : (V → ℝ) → ℝ} {i : V} (h : HasPartial Φ D i)
    (hD : Continuous D) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ u : V → Fin (n + 2),
      ¬IsMax (u i) → |(Φ (point n (up i u)) - Φ (point n u)) * (n + 1) - D (point n u)| ≤ ε := by
  have hK : IsCompact (Set.Icc (0 : V → ℝ) 1) := isCompact_Icc
  have hU := hK.uniformContinuousOn_of_continuous hD.continuousOn
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  have hlim : ∀ᶠ n : ℕ in atTop, 1 / (n + 1 : ℝ) < δ :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hδ
  filter_upwards [hlim] with n hn u hu
  have hp : 0 < (n + 1 : ℝ) := by positivity
  let t := point n u
  let a := t i
  let b := a + 1 / (n + 1 : ℝ)
  have hab : a < b := lt_add_of_pos_right _ (by positivity)
  have hb : point n (up i u) = Function.update t i b := point_up n hu
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (fun r => Φ (Function.update t i r))
    (fun r => D (Function.update t i r)) hab
    (fun r _ => (h.at t r).continuousAt.continuousWithinAt) fun r _ => h.at t r
  have hq : (Φ (point n (up i u)) - Φ (point n u)) * (n + 1) = D (Function.update t i c) := by
    rw [he, hb]
    simp only [b, add_sub_cancel_left, a, Function.update_eq_self, t]
    field_simp
  have hbI : b ∈ Set.Icc (0 : ℝ) 1 := by
    have := point_mem n (up i u) i
    rwa [hb, Function.update_self] at this
  have hcI : c ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(point_mem n u i).1.trans hc.1.le, hc.2.le.trans hbI.2⟩
  have hm : Function.update t i c ∈ Set.Icc (0 : V → ℝ) 1 := by
    constructor <;> intro j <;> by_cases hj : j = i
    · subst hj; simpa using hcI.1
    · simpa [hj] using (point_mem n u j).1
    · subst hj; simpa using hcI.2
    · simpa [hj] using (point_mem n u j).2
  have ht : t ∈ Set.Icc (0 : V → ℝ) 1 :=
    ⟨fun j => (point_mem n u j).1, fun j => (point_mem n u j).2⟩
  rw [hq, ← Real.dist_eq]
  refine (hd _ hm _ ht ?_).le
  refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun j => ?_) hn
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc.1.le)]
    have := hc.2
    simp only [b] at this
    linarith
  · rw [Function.update_of_ne hj, dist_self]
    positivity

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local.Gap
end
