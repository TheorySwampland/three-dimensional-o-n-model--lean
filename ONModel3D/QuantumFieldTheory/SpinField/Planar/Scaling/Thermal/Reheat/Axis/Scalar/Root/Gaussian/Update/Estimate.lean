module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Locate

/-! A single local reading and its signed sums. The pointwise
constant may depend on the lattice size. The moment bound is common
to the true state and every enclosing free volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

local notation "Ω" => SpinConfiguration 2

variable (N : Nets) (W : Grid.Window) (d : Length.Band)
    {ω : Sample} {i : Nets.Label} {S : Finset Nets.Label} {r : ℕ}

structure Estimate (d : Length.Band) (r p : ℕ) (L H : ℝ) (X : Observable) : Prop where
  continuous : Continuous X
  support : DependsOn X (box r : Set Site)
  pointwise : ∀ σ, |X σ| ≤ L
  mean : (∫ σ, X σ ∂(XY.freeState d).toMeasure) = 0
  moment : ∀ μ, Input d r μ → lpNorm X p μ.toMeasure ≤ H

namespace Estimate

variable {d : Length.Band} {p : ℕ} {L H L' H' : ℝ} {X Y : Observable}

theorem zero (hL : 0 ≤ L) (hH : 0 ≤ H) : Estimate d r p L H 0 := by
  refine ⟨continuous_const,fun _ _ _ => rfl,fun _ => by simpa using hL,integral_zero _ _,?_⟩
  intro μ _
  rwa [lpNorm_zero]

theorem mono (h : Estimate d r p L H X) (hl : L ≤ L') (hh : H ≤ H') :
    Estimate d r p L' H' X :=
  ⟨h.continuous,h.support,fun σ => (h.pointwise σ).trans hl,h.mean,
    fun μ hμ => (h.moment μ hμ).trans hh⟩

theorem integrable (h : Estimate d r p L H X) :
    Integrable X (XY.freeState d).toMeasure :=
  h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem sub (h : Estimate d r p L H X) (g : Estimate d r p L' H' Y) (hp : 1 ≤ p) :
    Estimate d r p (L + L') (H + H') (X-Y) := by
  refine ⟨h.continuous.sub g.continuous,fun _ _ he => congrArg₂ (· - ·)
    (h.support he) (g.support he),fun σ =>
    (abs_sub _ _).trans (add_le_add (h.pointwise σ) (g.pointwise σ)),?_,?_⟩
  · simp only [Pi.sub_apply]
    rw [integral_sub h.integrable g.integrable,h.mean,g.mean,sub_self]
  intro μ hμ
  have hi : MemLp X p μ.toMeasure :=
    h.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  exact (lpNorm_sub_le hi (by exact_mod_cast hp)).trans
    (add_le_add (h.moment μ hμ) (g.moment μ hμ))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Observable} {l k : ι → ℝ}
    (hp : 1 ≤ p) (h : ∀ i ∈ s, Estimate d r p (l i) (k i) (f i)) :
    Estimate d r p (∑ i ∈ s, l i) (∑ i ∈ s, k i) (∑ i ∈ s, f i) := by
  constructor
  · rw [show (∑ i ∈ s, f i) = (fun σ => ∑ i ∈ s, f i σ) by
      funext σ
      rw [Finset.sum_apply]]
    exact continuous_finsetSum _ fun i hi => (h i hi).continuous
  · intro σ τ he
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (h i hi).support he
  · intro σ
    rw [Finset.sum_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi => (h i hi).pointwise σ)
  · simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i hi => (h i hi).integrable)]
    exact Finset.sum_eq_zero fun i hi => (h i hi).mean
  intro μ hμ
  have hi (i : ι) (hi : i ∈ s) : MemLp (f i) p μ.toMeasure :=
    (h i hi).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  exact (lpNorm_sum_le hi (by exact_mod_cast hp)).trans
    (Finset.sum_le_sum fun i hi => (h i hi).moment μ hμ)

end Estimate
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update
