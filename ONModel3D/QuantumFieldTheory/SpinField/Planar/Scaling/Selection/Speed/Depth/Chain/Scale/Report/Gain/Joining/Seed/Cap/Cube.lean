module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Limit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Approximate the full prediction of an exterior reading by fixed
magnetic rows, then pass the quadratic price to the raw spin box. -/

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

open QFTInfra.Foundation
variable {A B : ℕ → Set Site} {U : Set (Point 2)} {μ : FieldLaw 2}

def Tables (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (μ : FieldLaw 2) (b : ℕ → Cut) (Y : ℕ → Ω → ℝ) (D : ℝ) :=
  ∀ j, ∃ Q : Row j → ℝ,
    (∀ r, Tendsto (fun i => ∫ σ in atom b j (field S z (a i)) r, Y i σ ∂ν.toMeasure)
      atTop (𝓝 (Q r))) ∧
    ∀ g : Row j → ℝ, (∀ r, g r ∈ Set.Icc (0:ℝ) 1) →
      cost (fun r => μ.toMeasure.real {ω | read b j ω = r}) Q g ≤ D^2

theorem record (hS : IsRawField S) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hb : Recovery.Block.Generates U μ b)
    (ht : Tables ν S z a μ b Y D) (hD : 0 < D) (j : ℕ) :
    ∀ᶠ i in atTop, (∀ σ, Y i σ ∈ Set.Icc (0:ℝ) 1) →
      let F := field S z (a i)
      (∫ σ, (Cell.mean ν b j F (Y i) (read b j (F σ)))^2 ∂ν.toMeasure) ≤ 2*D^2 := by
  obtain ⟨Q,hq,hc⟩ := ht j
  filter_upwards [stable (fun r => Recovery.Block.Limit.probability hS h hb r) hq hc hD] with i hi
  intro hy
  dsimp only
  rw [price ν b j (F := field S z (a i)) (lattice_scaled hS z (a i)).1]
  exact hi _ (Cell.mean_mem ν b j _ hy)

theorem cube (hS : IsRawField S) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hb : Recovery.Block.Generates U μ b) (ho : Recovery.Block.Distance.One A B ν S z a b)
    (ht : Tables ν S z a μ b Y D) (hD : 0 < D) :
    ∀ᶠ i in atTop, Measurable (Y i) → (∀ σ, Y i σ ∈ Set.Icc (0:ℝ) 1) →
      DependsOn (Y i) (B i) →
      (∫ σ, ((ν.toMeasure[Y i | information (A i)]) σ)^2 ∂ν.toMeasure) ≤ (3*D)^2 := by
  obtain ⟨j,hj⟩ := (ho (D^2) (sq_pos_of_pos hD)).exists
  filter_upwards [hj,record hS h hb ht hD j] with i hi hp
  intro hm hy hd
  let F := field S z (a i)
  let X := ν.toMeasure[Y i | information (A i)]
  let Z := fun σ => Cell.mean ν b j F (Y i) (read b j (F σ))
  have he : (∫ σ, (X σ - Z σ)^2 ∂ν.toMeasure) < D^2 := hi _ hm hy hd
  have hz : (∫ σ, (Z σ)^2 ∂ν.toMeasure) ≤ 2*D^2 := hp hy
  have ht : MemLp (Y i) 2 ν.toMeasure :=
    MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun σ =>
      (Real.norm_of_nonneg (hy σ).1).trans_le (hy σ).2)
  have hx : MemLp X 2 ν.toMeasure := ht.condExp one_le_two
  have hv : MemLp Z 2 ν.toMeasure := by
    have hF : Measurable F := (lattice_scaled hS z (a i)).1
    refine MemLp.of_bound (Cell.measurable_row b j hF _).aestronglyMeasurable 1
      (.of_forall fun σ => ?_)
    have hl := Cell.mean_mem ν b j F hy (read b j (F σ))
    exact (Real.norm_of_nonneg hl.1).trans_le hl.2
  have hd' : Integrable (fun σ => (X σ-Z σ)^2) ν.toMeasure := (hx.sub hv).integrable_sq
  have hv' : Integrable (fun σ => Z σ ^ 2) ν.toMeasure := hv.integrable_sq
  refine (integral_mono hx.integrable_sq ((hd'.add hv').const_mul (2:ℝ)) ?_).trans ?_
  · intro σ
    dsimp only [Pi.add_apply]
    nlinarith only [sq_nonneg (X σ - 2*Z σ)]
  rw [integral_const_mul,integral_add' hd' hv']
  linarith only [he,hz,sq_nonneg D]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
