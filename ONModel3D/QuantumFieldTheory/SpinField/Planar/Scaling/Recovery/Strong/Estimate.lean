module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Tactic.Linarith

/-! Use the same finite predictor of the limiting law on arbitrarily
fine meshes. The mean square error is against conditioning on every
physical spin of the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Mesh

open Critical Filter MeasureTheory Scaling NonGaussian
open Cell (Row atom mean read information)
open Stress.Fixed Stress.Fixed.Construction.Displacement
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {b : ℕ → Cut} {d : ℝ}

theorem physical_memLp (ν : ProbabilityMeasure Ω) (t : Spacing) {X : Ω → ℝ}
    (hX : MemLp X 2 ν.toMeasure) :
    MemLp (physical ν t X) 2 ν.toMeasure :=
  hX.condExp one_le_two

theorem estimate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : Recovery.Layer.ThreeStep hν) (hb : Generates μ b)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {Y : Field 2 → ℝ} (hY : Continuous Y) (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ᶠ i in atTop, DependsOn (Y ∘ field S z (a i)) (axisReflection 0 0 '' sites (a i)))
    (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
      let F := field S z (a i)
      (∫ σ, (physical ν (a i) (Y ∘ F) σ - Record.mean μ b j Y (read b j (F σ)))^2
        ∂ν.toMeasure) < d := by
  have hε : 0 < d/6 := by positivity
  filter_upwards [uniform hν hS hs hb ha h hμ hε] with j hj
  filter_upwards [hj, hw, (finite hS h hb hY hy j).eventually_lt_const hε] with i hi hi' hz F
  have hf : Measurable F := (lattice_scaled hS z (a i)).1
  have hx := hY.measurable.comp hf
  have hX : MemLp (Y ∘ F) 2 ν.toMeasure :=
    MemLp.of_bound hx.aestronglyMeasurable 1 (.of_forall fun σ => by
      rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg (hy _).1]
      exact (hy _).2)
  have h₁ := hi (Y ∘ F) hx (fun σ => hy (F σ)) hi'
  have hm := Coupling.row_memLp ν.toMeasure b j (mean ν b j F (Y ∘ F)) hf
  have hn := Coupling.row_memLp ν.toMeasure b j (Record.mean μ b j Y) hf
  have hp := Coupling.chain (physical_memLp ν (a i) hX) hm hn hn
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, add_zero] at hp
  dsimp only at hz
  exact hp.trans_lt (by linarith only [h₁,hz])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Mesh
end
