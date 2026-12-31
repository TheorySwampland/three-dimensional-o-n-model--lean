module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Scalar.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Weight
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Approx

/-! Magnetic complex scalar readings are closed under mean absolute
approximation of a bounded target. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Coefficient

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Contact.Outer.Multiply.Clamp Equator.Contact.Outer.Multiply.Clamp.Inner
open Equator.Contact.Outer.Multiply.Clamp.Inner.Magnetic
open Equator.Contact.Outer.Multiply.Magnetic (ComplexScalar)
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open scoped Topology MeasureTheory Matrix.Norms.L2Operator

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {μ : FieldLaw 2}
    {β : ℕ → Band} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {V : Ultrafilter Index} {f : Index → Config → ℂ}

private theorem component_of_approx (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    (hg : MeasurePreserving g ρ μ.toMeasure) (hm : ∀ p, Measurable (f p))
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ p σ, ‖f p σ‖ ≤ C)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ x, |L x| ≤ ‖x‖)
    (h : ∀ ε > 0, ∃ F : Index → Config → ℂ,
      Scalar ρ μ π g Prod.fst V (fun p σ => L (F p σ)) ∧
      (∀ p, MemLp (F p) 2 (XY.freeState (β p.1)).toMeasure) ∧ ∀ᶠ p in V, (∫ σ, ‖f p σ - F p σ‖ ∂(XY.freeState (β p.1)).toMeasure) ≤ ε) :
    Scalar ρ μ π g Prod.fst V (fun p σ => L (f p σ)) := by
  have hmF (p : Index) : MemLp (f p) 2 (XY.freeState (β p.1)).toMeasure :=
    MemLp.of_bound (hm p).aestronglyMeasurable C (.of_forall (hf p))
  have hmem {p : Index} {K : Config → ℂ} (hK : MemLp K 2 (XY.freeState (β p.1)).toMeasure) : MemLp (fun σ => L (K σ)) 2 (XY.freeState (β p.1)).toMeasure :=
    hK.mono (L.continuous.comp_aestronglyMeasurable hK.aestronglyMeasurable)
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hL (K σ)))
  refine Product.Scalar.of_approx hπ hg (fun p => L.continuous.measurable.comp (hm p)) hC
    (fun p σ => (hL (f p σ)).trans (hf p σ)) ?_
  intro ε hε
  obtain ⟨F,hFS,hF,herr⟩ := h ε hε
  refine ⟨fun p σ => L (F p σ),hFS,fun p => hmem (p := p) (hF p),?_⟩
  filter_upwards [herr] with p hp
  have h₁ := (((hmem (p := p) (hmF p)).sub (hmem (p := p) (hF p))).integrable (by norm_num)).abs
  have h₂ := (((hmF p).sub (hF p)).norm).integrable (by norm_num)
  exact (integral_mono h₁ h₂
    (fun σ => by simpa only [Pi.sub_apply,map_sub] using hL (f p σ-F p σ))).trans hp

/-- Approximation in mean norm by magnetic readings is enough for a
bounded complex target. -/
theorem of_approx (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure)
    (hg : MeasurePreserving g ρ μ.toMeasure) (hm : ∀ p, Measurable (f p))
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ p σ, ‖f p σ‖ ≤ C)
    (h : ∀ ε > 0, ∃ F : Index → Config → ℂ,
      ComplexScalar ρ μ π g V F ∧ (∀ p, MemLp (F p) 2 (XY.freeState (β p.1)).toMeasure) ∧
      ∀ᶠ p in V, (∫ σ, ‖f p σ-F p σ‖ ∂(XY.freeState (β p.1)).toMeasure) ≤ ε) :
    ComplexScalar ρ μ π g V f := by
  constructor
  · refine component_of_approx hπ hg hm hC hf Complex.reCLM Complex.abs_re_le_norm ?_
    intro ε hε
    obtain ⟨F,hf,hF,herr⟩ := h ε hε
    exact ⟨F,hf.re,hF,herr⟩
  · refine component_of_approx hπ hg hm hC hf Complex.imCLM Complex.abs_im_le_norm ?_
    intro ε hε
    obtain ⟨F,hf,hF,herr⟩ := h ε hε
    exact ⟨F,hf.im,hF,herr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Coefficient
end
