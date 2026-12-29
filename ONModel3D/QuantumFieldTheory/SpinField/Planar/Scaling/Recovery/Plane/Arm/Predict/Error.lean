module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Forecast.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Ring

/-! Projection loss of a planar reading given the exterior of a finite hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Predict


open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Plane (block layer sample data place)
open Scaling.Equator.Loop.Time.Light (Index Patch)
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open Scaling.Equator.Contact.Outer.Entry.Reveal (seen seen_le)
open Scaling.Equator.Contact.Outer.Multiply.Magnetic (measurable_value)
open Hole (Reading)
open Hole.Forecast (forecast)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem reading_mem (ν : ProbabilityMeasure (SpinConfiguration 2)) (b : Reading) :
    MemLp b.value 2 ν.toMeasure :=
  MemLp.of_bound (measurable_value b).aestronglyMeasurable 1
    (.of_forall fun σ => (Real.norm_eq_abs (b.value σ)).trans_le (b.le_one _))

theorem readable {A : Set Sweep.Site} {b : Reading}
    (hs : ∀ k ∈ b.s, k.1 ∈ A) : Measurable[seen A] b.value := by
  rw [Scaling.Equator.Contact.Outer.Entry.seen_eq_information]
  apply Cell.measurable_local (measurable_value b)
  intro σ τ h
  apply congrArg b.f
  funext k
  change Scaling.Equator.Plane.digit k.val.2 (σ (place k.val.1)) =
    Scaling.Equator.Plane.digit k.val.2 (τ (place k.val.1))
  rw [h _ (Set.mem_image_of_mem _ (hs _ k.property))]

abbrev estimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Sweep.Site)
    (b : Reading) := ν.toMeasure[b.value | seen (A : Set Sweep.Site)ᶜ]

def loss (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Sweep.Site)
    (b : Reading) := ∫ σ, (b.value σ - estimate ν A b σ)^2 ∂ν.toMeasure

theorem error (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Sweep.Site)
    (b c : Reading) (hc : ∀ k ∈ c.s, k.1 ∉ A) :
    ‖b.lattice ν - c.lattice ν‖^2 = loss ν A b +
      ∫ σ, (c.value σ - estimate ν A b σ)^2 ∂ν.toMeasure := by
  let E := estimate ν A b
  have hE : MemLp E 2 ν.toMeasure := (reading_mem ν b).condExp one_le_two
  have he : Measurable[seen (A : Set Sweep.Site)ᶜ] E := stronglyMeasurable_condExp.measurable
  have ht := (reading_mem ν c).sub hE
  have hU : Measurable[seen (A : Set Sweep.Site)ᶜ] (c.value - E) := (readable (A := (A : Set Sweep.Site)ᶜ) hc).sub he
  have hf := reading_mem ν b
  have h₀ : ∫ σ, (c.value σ-E σ)*(b.value σ-E σ) ∂ν.toMeasure = 0 := by
    simp only [mul_sub]
    have h₁ : Integrable (fun σ => (c.value σ-E σ)*b.value σ) ν.toMeasure := ht.integrable_mul hf
    have h₂ : Integrable (fun σ => (c.value σ-E σ)*E σ) ν.toMeasure := ht.integrable_mul hE
    rw [integral_sub h₁ h₂]
    refine sub_eq_zero.mpr ?_
    exact (integral_condExp (seen_le _)).symm.trans
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hU.stronglyMeasurable
        (ht.integrable_mul hf) (hf.integrable one_le_two)))
  have hfe := hf.sub hE
  have h₁ : Integrable (fun σ => (b.value σ-E σ)^2) ν.toMeasure := hfe.integrable_sq
  have h₂ : Integrable (fun σ => (c.value σ-E σ)^2) ν.toMeasure := ht.integrable_sq
  have h₃ : Integrable (fun σ => (c.value σ-E σ)*(b.value σ-E σ)) ν.toMeasure :=
    ht.integrable_mul hfe
  rw [Reading.norm_sub_lattice_sq,loss]
  refine Eq.trans ?_ (integral_add h₁ h₂)
  calc
    _ = ∫ σ, (b.value σ-E σ)^2 + (c.value σ-E σ)^2 -
              2*((c.value σ-E σ)*(b.value σ-E σ)) ∂ν.toMeasure := by
        apply integral_congr_ae
        exact .of_forall fun _ => by ring
    _ = _ := by
        refine (integral_sub (h₁.add h₂) (h₃.const_mul 2)).trans ?_
        simp only [integral_const_mul,h₀,mul_zero,sub_zero,Pi.add_apply]
        rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Predict
end
