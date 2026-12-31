module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The law of the exterior weight on a fixed finite record suffices.
Use the quadratic dual expression to avoid divisions by small
record probabilities in passing to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical Scaling
open Recovery
open Recovery.Cell (Row atom read information)
open Recovery.Strong.Mesh (field)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {b : ℕ → Cut} {Y : ℕ → Ω → ℝ} {j : ℕ} {D : ℝ}

def cost {A : Type} [Fintype A] (p q g : A → ℝ) :=
  ∑ r, (2*q r*g r - p r*g r^2)

theorem stable {A : Type} [Fintype A] {p q : ℕ → A → ℝ} {P Q : A → ℝ}
    (hp : ∀ r, Tendsto (fun i => p i r) atTop (𝓝 (P r)))
    (hq : ∀ r, Tendsto (fun i => q i r) atTop (𝓝 (Q r)))
    (h : ∀ g : A → ℝ, (∀ r, g r ∈ Set.Icc (0:ℝ) 1) → cost P Q g ≤ D^2)
    (hD : 0 < D) :
    ∀ᶠ i in atTop, ∀ g : A → ℝ, (∀ r, g r ∈ Set.Icc (0:ℝ) 1) → cost (p i) (q i) g ≤ 2*D^2 := by
  let err (i : ℕ) (r : A) := 2*|q i r - Q r| + |p i r - P r|
  have ht : Tendsto (fun i => ∑ r, err i r) atTop (𝓝 0) := by
    have he (r : A) : Tendsto (fun i => err i r) atTop (𝓝 0) := by
      simpa [err] using (((hq r).sub_const (Q r)).abs.const_mul 2).add ((hp r).sub_const (P r)).abs
    simpa using tendsto_finsetSum univ (fun r _ => he r)
  filter_upwards [ht.eventually (gt_mem_nhds (sq_pos_of_pos hD))] with i hi
  intro g hg
  have he : cost (p i) (q i) g - cost P Q g ≤ ∑ r, err i r := by
    rw [cost,cost,← sum_sub_distrib]
    refine sum_le_sum fun r _ => ?_
    have h₁ := (mul_le_of_le_one_right (abs_nonneg (q i r-Q r)) (hg r).2)
    have h₂ := (mul_le_of_le_one_right (abs_nonneg (p i r-P r))
      (pow_le_one₀ (hg r).1 (hg r).2 (n := 2)))
    have h₃ := mul_le_mul_of_nonneg_right (le_abs_self (q i r-Q r)) (hg r).1
    have h₄ := mul_le_mul_of_nonneg_right (neg_le_abs (p i r-P r)) (sq_nonneg (g r))
    unfold err
    linarith only [h₁,h₂,h₃,h₄]
  linarith only [he,h g hg,hi]

theorem price (ν : ProbabilityMeasure Ω) (b : ℕ → Cut) (j : ℕ) {F : Ω → Field 2}
    (hF : Measurable F) (X : Ω → ℝ) :
    (∫ σ, (Cell.mean ν b j F X (read b j (F σ)))^2 ∂ν.toMeasure) =
      cost (fun r => ν.toMeasure.real (atom b j F r))
        (fun r => ∫ σ in atom b j F r, X σ ∂ν.toMeasure) (Cell.mean ν b j F X) := by
  let g := Cell.mean ν b j F X
  let f := fun σ => g (read b j (F σ)) ^ 2
  have hi : Integrable f ν.toMeasure := Cell.integrable_row ν b j hF (fun r => g r ^ 2)
  have he := integral_iUnion_fintype (Cell.measurable_atom b j hF) (Cell.disjoint b j F)
    (fun _ => hi.integrableOn)
  rw [Cell.partition,setIntegral_univ] at he
  refine he.trans (sum_congr rfl fun r _ => ?_)
  have ha : Set.EqOn f (fun _ => g r ^ 2) (atom b j F r) := by
    intro σ hσ
    dsimp only [f]
    rw [show read b j (F σ) = r from hσ]
  dsimp only
  rw [setIntegral_congr_fun (Cell.measurable_atom b j hF r) ha,setIntegral_const,smul_eq_mul,
    ← Strong.Mesh.mass ν F X b j r]
  unfold g
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
