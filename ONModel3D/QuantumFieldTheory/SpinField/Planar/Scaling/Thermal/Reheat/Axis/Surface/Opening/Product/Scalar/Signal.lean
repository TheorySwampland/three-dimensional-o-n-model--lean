module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Scalar.Arithmetic

/-! Multiply bounded thermal readings and select their coordinates by
finite labels. Positivity keeps the regularized square roots bounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Signal

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Redraw (flag)
open scoped Topology

variable {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {μ : FieldLaw 2}
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {j : ι → ℕ} {V : Ultrafilter ι}

variable {f h : ι → Config → ℝ}

variable [IsProbabilityMeasure ρ] {β : ℕ → Band}

theorem mul (hf : Signal ρ μ π g j V f) (hh : Signal ρ μ π g j V h)
    (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hg : MeasurePreserving g ρ μ.toMeasure) :
    Signal ρ μ π g j V (fun p σ => f p σ * h p σ) := by
  obtain ⟨C,hC,hc⟩ := hf.bounded
  obtain ⟨D,hD,hd⟩ := hh.bounded
  refine ⟨fun p => (hf.measurable p).mul (hh.measurable p),⟨C*D,mul_nonneg hC hD,?_⟩,
    Product.Scalar.mul hf.scalar hh.scalar hπ hg (fun p => hf.mem _ p) (fun p => hh.mem _ p) hC hD hc hd⟩
  intro p σ
  rw [abs_mul]
  exact mul_le_mul (hc p σ) (hd p σ) (abs_nonneg _) hC

theorem sqrt (hf : Signal ρ μ π g j V f) (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    (hg : MeasurePreserving g ρ μ.toMeasure) (hn : ∀ p σ, 0 ≤ f p σ) :
    Signal ρ μ π g j V (fun p σ => Real.sqrt (f p σ)) := by
  obtain ⟨C,hC,hc⟩ := hf.bounded
  have hb (p : ι) (σ : Config) := (le_abs_self _).trans (hc p σ)
  exact ⟨fun p => Real.continuous_sqrt.measurable.comp (hf.measurable p),
    ⟨_,Real.sqrt_nonneg C,fun p σ =>
      (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_sqrt (hb p σ))⟩,
    Product.Scalar.sqrt hf.scalar hπ hg (fun p => hf.mem _ p) hC (fun p σ => ⟨hn p σ,hb p σ⟩)⟩

theorem inv_add (hf : Signal ρ μ π g j V f) (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    (hg : MeasurePreserving g ρ μ.toMeasure) (hn : ∀ p σ, 0 ≤ f p σ) {r : ℝ} (hr : 0 < r) :
    Signal ρ μ π g j V (fun p σ => (r + f p σ)⁻¹) := by
  obtain ⟨C,hC,hc⟩ := hf.bounded
  refine ⟨fun p => (measurable_const.add (hf.measurable p)).inv,⟨r⁻¹,by positivity,?_⟩,
    Product.Scalar.inv_add hf.scalar hπ hg (fun p => hf.mem _ p) hC hr
      (fun p σ => ⟨hn p σ,(le_abs_self _).trans (hc p σ)⟩)⟩
  intro p σ
  rw [abs_of_nonneg (inv_nonneg.mpr (add_nonneg hr.le (hn p σ)))]
  exact inv_anti₀ hr (le_add_of_nonneg_right (hn p σ))

theorem div_sqrt (hf : Signal ρ μ π g j V f) (hh : Signal ρ μ π g j V h)
    (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hg : MeasurePreserving g ρ μ.toMeasure)
    (hn : ∀ p σ, 0 ≤ h p σ) {r : ℝ} (hr : 0 < r) :
    Signal ρ μ π g j V (fun p σ => f p σ / Real.sqrt (h p σ + r)) := by
  have hx := sqrt (inv_add hh hπ hg hn hr) hπ hg
    (fun p σ => inv_nonneg.mpr (add_nonneg hr.le (hn p σ)))
  simpa only [Real.sqrt_inv,div_eq_mul_inv,add_comm r] using mul hf hx hπ hg

theorem select {I : Type*} [Fintype I] [DecidableEq I] {a : ι → Config → I}
    {b : I → ι → Config → ℝ} (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    (hg : MeasurePreserving g ρ μ.toMeasure)
    (ha : ∀ i, Signal ρ μ π g j V (fun p σ => flag i (a p σ)))
    (hb : ∀ i, Signal ρ μ π g j V (b i)) :
    Signal ρ μ π g j V (fun p σ => b (a p σ) p σ) := by
  let c (i : I) (p : ι) (σ : Config) := flag i (a p σ) * b i p σ
  have hc (i : I) : Signal ρ μ π g j V (c i) := mul (ha i) (hb i) hπ hg
  have he : (fun p σ => b (a p σ) p σ) = fun p σ => ∑ i, c i p σ := by
    funext p σ
    simp [c,flag,ite_mul]
  rw [he]
  choose C hC hB using fun i => (hc i).bounded
  refine ⟨fun p => Finset.measurable_fun_sum _ fun i _ => (hc i).measurable p,
    ⟨∑ i, C i,Finset.sum_nonneg fun i _ => hC i,?_⟩,
    Product.Scalar.sum Finset.univ (b := c) hπ hg (fun i _ => (hc i).scalar) (fun i _ p => (hc i).mem _ p)⟩
  intro p σ
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => hB i p σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Signal
end
