module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Locate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Posterior.Signal

/-! Moment estimates for one local reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (β) in
structure Estimate (ν : Grid.Law) (r : ℕ) (L H : ℝ) (X : Observable) : Prop where
  support : DependsOn X (box r : Set Site)
  pointwise : ∀ σ, |X σ| ≤ L
  mean : (∫ σ, X σ ∂ν.toMeasure) = 0
  moment : ∀ μ, Grid.Input β ν r μ →
    MemLp X 6 μ.toMeasure ∧ lpNorm X 6 μ.toMeasure ≤ H

namespace Estimate
open Stress.Fixed.Construction.Mesh.Root.Nets.Estimate

variable {ν : Grid.Law} {r : ℕ} {L H D K : ℝ} {X Y : Observable}

theorem zero (hL : 0 ≤ L) (hH : 0 ≤ H) : Estimate β ν r L H 0 := by
  refine ⟨fun _ _ _ => rfl, fun _ => by simpa using hL, integral_zero _ _,
    fun μ _ => ⟨MemLp.zero, ?_⟩⟩
  rwa [lpNorm_zero]

theorem mono (h : Estimate β ν r L H X) (hl : L ≤ D) (hh : H ≤ K) : Estimate β ν r D K X :=
  ⟨h.support, fun σ => (h.pointwise σ).trans hl, h.mean, fun μ hμ =>
    ⟨(h.moment μ hμ).1, (h.moment μ hμ).2.trans hh⟩⟩

theorem integrable (h : Estimate β ν r L H X) : Integrable X ν.toMeasure :=
  (h.moment ν (Or.inl rfl)).1.integrable (by norm_num)

theorem sub (h : Estimate β ν r L H X) (g : Estimate β ν r D K Y) :
    Estimate β ν r (L + D) (H + K) (X - Y) := by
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
    {l k : ι → ℝ} (h : ∀ i ∈ s, Estimate β ν r (l i) (k i) (f i)) :
    Estimate β ν r (∑ i ∈ s, l i) (∑ i ∈ s, k i) (∑ i ∈ s, f i) := by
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

end Estimate

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {ω : Sample} {i j : Nets.Label}
    {r : ℕ} {S : Finset Nets.Label}

theorem read_eq (hν : Row β ν) (p : Part)
    (hr : 2 * N.reach ≤ r) (ha : N.anchor ω i ∈ box N.reach) (hs : S ⊆ N.cut ω i)
    (hi : i ∈ S) :
    N.read W ν p ω i S =
      Grid.centered ν (Grid.root ν (N.depth i.1) p (N.located W ν ω i S hi r (N.point ω))) := by
  funext σ
  rw [Nets.read,dite_eq_left hi]
  refine Posterior.centered_translate (U := N.table W ν ω i S hi)
    (T := N.located W ν ω i S hi r (N.point ω)) hν (N.anchor ω i) (Equiv.refl ↥S) rfl
    (fun _ => rfl) (fun j a τ => N.channel_global W hr ha (hs j.property) none a τ)
    ?_ (N.depth i.1) p σ
  intro j b a τ
  exact congrArg (fun x : ℝ => N.factor i j b • x)
    (N.channel_global W hr ha (hs j.property) (some b) a τ)

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {ω : Sample} {i k : Nets.Label}
    {r : ℕ} {S : Finset Nets.Label}

theorem read_survey (hν : Row β ν) (p : Part)
    (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0) (hi : i ∈ N.larger.cut ω k)
    (hs : S ⊆ N.cut ω i) (hi' : i ∈ S) :
    N.read W ν p ω i S =
      Grid.centered ν (Grid.root ν (N.depth k.1) p (N.survey W ν r ω k S ⟨i,hi'⟩)) := by
  rw [N.survey_root]
  funext σ
  rw [Nets.read,dite_eq_left hi']
  refine Posterior.centered_translate (U := N.table W ν ω i S hi')
    (T := N.located W ν ω i S hi' r (N.point ω)) hν (N.anchor ω i) (Equiv.refl ↥S) rfl
    (fun _ => rfl) (fun j a τ => N.mark_channel W hr ha hi (hs j.property) none a τ)
    ?_ (N.depth i.1) p σ
  intro j b a τ
  exact congrArg (fun x : ℝ => N.factor i j b • x)
    (N.mark_channel W hr ha hi (hs j.property) (some b) a τ)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
