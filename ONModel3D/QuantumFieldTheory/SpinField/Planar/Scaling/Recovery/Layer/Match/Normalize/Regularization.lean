module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fix the regularization before choosing the auxiliary windows.
A second moment bound for the main windows and a mean-square
energy tolerance suffice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize

open MeasureTheory
open UniqueCFT.Report (Law)
open Draw (Stable variation)
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
local notation "Ω" => SpinConfiguration 2

variable {K M lo hi ε : ℝ}

theorem parameters (hK : 0 ≤ K) (hm : 0 ≤ M) (hlo : 0 < lo) (hhi : lo ≤ hi)
    (he : 0 < ε) :
    ∃ R t : ℝ, 0 < R ∧ 0 < t ∧ t ≤ 1 ∧
      2/R^2 * M + K*R * cost t lo hi M (t^2) ≤ ε := by
  let R := Real.sqrt (2*M/(ε/2)+1)
  have hr : 0 < R := by unfold R; positivity
  have h : 2/R^2 * M ≤ ε/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (ε/2),
      ← div_le_iff₀ (by positivity)]
    rw [show R^2 = 2*M/(ε/2)+1 from Real.sq_sqrt (by positivity)]
    exact le_add_of_nonneg_right zero_le_one
  let B := K*R * (1/lo + hi*(M+1))
  have hh := hlo.trans_le hhi
  have hb : 0 ≤ B := by unfold B; positivity
  let t := min 1 (ε/2/(B+1))
  have ht : 0 < t := by unfold t; positivity
  refine ⟨R,t,hr,ht,min_le_left _ _,?_⟩
  have hc : K*R * cost t lo hi M (t^2) = t*B := by
    unfold cost B
    field_simp
  have ha : t*B ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le).trans
      ((le_div_iff₀ (show 0 < B+1 by positivity)).mp (min_le_right _ _))
  rw [hc]
  linarith only [ha,h]

variable {I A : Type} [Fintype I] [Fintype A] {T : (I → ℝ) → Law A}

theorem regularization (h : Stable T K) (hm : 0 ≤ M)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    ∀ {J : Type} [Fintype J] {X : Ω → Slot I J → ℝ} {π : State} {c : ℝ},
      c ∈ Set.Icc lo hi → Continuous X →
      (∫ σ, power (X σ) ∂π.toMeasure) ≤ M →
      (∫ σ, (energy (X σ)-1)^2 ∂π.toMeasure) ≤ (t^2)^2 →
      (∫ σ, variation (table J t T (c • X σ)) (T (main (X σ))) ∂π.toMeasure) ≤ ε := by
  obtain ⟨R,t,hR,ht,hb,hu⟩ := parameters h.nonneg hm hlo hhi he
  exact ⟨t,ht,hb,fun hc hx hp hq => (mean h ht hb hlo hc hR hx hp hq).trans hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize
