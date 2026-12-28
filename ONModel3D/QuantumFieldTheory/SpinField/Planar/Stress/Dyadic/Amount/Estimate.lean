module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Regular

/-!
# Bounds for individual centered readings and their signed sums

The deterministic bound L is only used to justify the Palm average for
each spin configuration. The uniform moment bound H is kept separate
throughout the summation over displacements.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

structure Estimate (ν : Grid.Law) (r : ℕ) (L H : ℝ) (X : Observable) : Prop where
  support : DependsOn X (box r : Set Site)
  pointwise : ∀ σ, |X σ| ≤ L
  mean : (∫ σ, X σ ∂ν.toMeasure) = 0
  moment : ∀ μ, Grid.Input ν r μ →
    MemLp X 6 μ.toMeasure ∧ lpNorm X 6 μ.toMeasure ≤ H

namespace Estimate

variable {ν : Grid.Law} {r : ℕ} {L H D K : ℝ} {X Y : Observable}

theorem zero (hL : 0 ≤ L) (hH : 0 ≤ H) : Estimate ν r L H 0 := by
  refine ⟨fun _ _ _ => rfl, fun _ => by simpa using hL, integral_zero _ _,
    fun μ _ => ⟨MemLp.zero, ?_⟩⟩
  rwa [lpNorm_zero]

theorem mono (h : Estimate ν r L H X) (hl : L ≤ D) (hh : H ≤ K) : Estimate ν r D K X :=
  ⟨h.support, fun σ => (h.pointwise σ).trans hl, h.mean, fun μ hμ =>
    ⟨(h.moment μ hμ).1, (h.moment μ hμ).2.trans hh⟩⟩

theorem integrable (h : Estimate ν r L H X) : Integrable X ν.toMeasure :=
  (h.moment ν (Or.inl rfl)).1.integrable (by norm_num)

theorem sub (h : Estimate ν r L H X) (g : Estimate ν r D K Y) :
    Estimate ν r (L + D) (H + K) (X - Y) := by
  constructor
  · intro σ τ e
    exact congrArg₂ (· - ·) (h.support e) (g.support e)
  · intro σ
    exact (abs_sub _ _).trans (add_le_add (h.pointwise σ) (g.pointwise σ))
  · simp only [Pi.sub_apply]
    rw [integral_sub h.integrable g.integrable, h.mean, g.mean, sub_self]
  · intro μ hμ
    obtain ⟨hx, hx'⟩ := h.moment μ hμ
    obtain ⟨hy, hy'⟩ := g.moment μ hμ
    exact ⟨hx.sub hy, (lpNorm_sub_le hx (by norm_num)).trans (add_le_add hx' hy')⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Observable}
    {l k : ι → ℝ} (h : ∀ i ∈ s, Estimate ν r (l i) (k i) (f i)) :
    Estimate ν r (∑ i ∈ s, l i) (∑ i ∈ s, k i) (∑ i ∈ s, f i) := by
  constructor
  · intro σ τ e
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (h i hi).support e
  · intro σ
    rw [Finset.sum_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi => (h i hi).pointwise σ)
  · simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i hi => (h i hi).integrable)]
    exact Finset.sum_eq_zero fun i hi => (h i hi).mean
  · intro μ hμ
    have hm (i : ι) (hi : i ∈ s) := ((h i hi).moment μ hμ).1
    exact ⟨memLp_finsetSum' _ hm, (lpNorm_sum_le hm (by norm_num)).trans
      (Finset.sum_le_sum fun i hi => ((h i hi).moment μ hμ).2)⟩

theorem sum_const {ι : Type*} {s : Finset ι} {f : ι → Observable}
    (h : ∀ i ∈ s, Estimate ν r L H (f i)) :
    Estimate ν r (s.card * L) (s.card * H) (∑ i ∈ s, f i) := by
  simpa only [Finset.sum_const,nsmul_eq_mul] using
    sum (l := fun _ => L) (k := fun _ => H) h

end Estimate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
