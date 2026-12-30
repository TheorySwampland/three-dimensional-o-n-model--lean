module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Score.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Average
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single exponential clipping level for all sensors and both colors.
The cost of the distant wall and both tails still decays exponentially
after the height refresh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score

open Filter MeasureTheory
open Stress.Fixed.Construction Mesh
open Response.Annulus (Budget charge)
open Selection.Observation.Estimate.Discrete.Change
open Equator.Trace.Source.Local.Report.External
open Equator.Trace.Source.Local.Report.External.Shell (total)
open Real (exp)

def cutoff (β M : ℝ) := exp (β/4*M)

def wallCost (D h K B β M : ℝ) :=
  216 * K * D^2 * h⁻¹ * (1 + 4*B) * exp (-(Rigid.decay β * M))

def price (W : Grid.Window) (k : ℕ) (d h K β M : ℝ) :=
  wallCost (total k 0 d h) h K (budget W k) β M + 2 * Shell.price W k 0 d h K β M

theorem refresh_cost (P : ℝ) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ M : ℝ in atTop, ∀ {K D h B : ℝ} {F : Height.Label → ℝ},
      0 ≤ K → 1 ≤ D → 0 < h → 0 ≤ B → Budget F (D * charge P β M) →
      Budget (fun η => 216 * K * D * h⁻¹ * (cutoff β M * F η + 4*B/cutoff β M))
        (wallCost D h K B β M) := by
  filter_upwards [Mesh.Root.Block.absorb P 3 hβ,eventually_ge_atTop (0:ℝ)]
    with M he hM K D h B F hK hD hh hB hf
  have hd := zero_le_one.trans hD
  have hc : 0 < cutoff β M := Real.exp_pos _
  have h₁ : (cutoff β M)⁻¹ ≤ exp (-(Rigid.decay β * M)) := by
    rw [cutoff,← Real.exp_neg,Real.exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by linarith)) hM
  have h₂ : cutoff β M * charge P β M ≤ (cutoff β M)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left he hc.le).trans_eq ?_
    rw [cutoff,← Real.exp_add,← Real.exp_neg]
    congr 1
    ring
  have hi := (hf.integrable.const_mul (cutoff β M)).add (integrable_const (4*B/cutoff β M))
  refine ⟨fun η => by have := hf.nonneg η; positivity, hi.const_mul _, ?_⟩
  rw [integral_const_mul,integral_add (hf.integrable.const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  have h₃ : cutoff β M * (∫ η, F η ∂Height.law.toMeasure) ≤ D * exp (-(Rigid.decay β * M)) := by
    refine (mul_le_mul_of_nonneg_left hf.mean hc.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h₂.trans h₁) hd
  have h₄ : 4*B/cutoff β M ≤ 4*B * (D * exp (-(Rigid.decay β * M))) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (h₁.trans (le_mul_of_one_le_left (Real.exp_pos _).le hD)) (by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by positivity :
    0 ≤ 216 * K * D * h⁻¹)).trans_eq ?_
  unfold wallCost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Score
end
