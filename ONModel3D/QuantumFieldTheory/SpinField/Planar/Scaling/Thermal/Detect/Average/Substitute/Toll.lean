module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Toll
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Exclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.History
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith

/-! Averaging the remaining flag term avoids any pointwise lower bound
on the posterior probability of a good input, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

namespace Exclusion
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Exclusion

variable {E : Set Magnetic.Sample} (e : Exclusion L Z D A E)
include e

/-- Even when a conditional good mass is tiny, its averaged information
cost is controlled by the unconditional bad mass. -/
theorem flag (h : History β ν U L Z D A) (h' : History β ν U (L ∪ P) Z D A) (X : ℝ) :
    let f := fun p => (h'.prior X p).flag (h.prior X p) (good E Z p)
    Integrable f (Magnetic.law ν X A) ∧
      (∫ p, f p ∂Magnetic.law ν X A) ≤ (Magnetic.law ν X A).real E := by
  intro f
  let e' := e.mono (show L ⊆ L ∪ P from subset_union_left)
  let r := fun p => (h.prior X p).share (good E Z p)
  let u := fun p => -Real.log (r p)
  have hu : Measurable u := ((Exclusion.good_measurable e) h X).log.neg
  have hu' : Magnetic.On L D A u := fun p q hs hn hm =>
    congrArg (fun x => -Real.log x) ((Exclusion.good_uses e) h X p q hs hn hm)
  have hv : Magnetic.On (L ∪ P) D A u := fun p q hs =>
    hu' p q (fun i hi => hs i (mem_union_left _ hi))
  have hr (p) : r p ∈ Set.Icc (0 : ℝ) 1 := (h.prior X p).share_mem _
  have hf : Measurable f := ((Exclusion.good_measurable e') h' X).mul hu
  have hn (p) : 0 ≤ f p := mul_nonneg ((h'.prior X p).share_mem _).1
    (neg_nonneg.mpr (Real.log_nonpos (hr p).1 (hr p).2))
  obtain ⟨hi, he⟩ := (Exclusion.probability e) h X
  rw [← he]
  apply integral_le_of_lintegral hf hn hi (fun p => ((h.prior X p).share_mem _).1)
  change (∫⁻ p, ENNReal.ofReal ((h'.prior X p).share (good E Z p) * u p)
    ∂Magnetic.law ν X A) ≤ _
  rw [(Exclusion.weighted_good e') h' X hu hv, ← (Exclusion.weighted_good e) h X hu hu']
  apply lintegral_mono
  intro p
  apply ENNReal.ofReal_le_ofReal
  have he' : r p + (h.prior X p).share (good E Z p)ᶜ = 1 :=
    (h.prior X p).share_add (e.measurable_good p)
  change r p * (-Real.log (r p)) ≤ _
  linarith only [he', Real.self_sub_one_le_mul_log (hr p).1]

end Exclusion

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

open scoped Real

variable (β) in
/-- The two posterior histories in a comparison. The old white
panel may extend outside the windows used by the new experiment. -/
structure Frame (ν : Channel.State) (U P L Z : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) : Prop where
  region : LayerBridge.Surface.InRegion β U ν
  target : P ⊆ U
  before : History β ν U L Z D A
  after : History β ν U (L ∪ P) Z D A

namespace Frame
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Frame

variable (s : Frame β ν U P L Z D A) {E : Set Magnetic.Sample} {b : ℝ}
include s

theorem history : L ⊆ U := s.before.inside

/-- Per-history overhead from conditioning on the good subset. -/
def overhead (r : Frame β ν U P L Z D A) (E : Set Magnetic.Sample) (X : ℝ) (p : Magnetic.Sample) : ℝ :=
  let u := r.after.prior X p
  let v := r.before.prior X p
  let G := good E Z p
  2 * (u.share Gᶜ + v.share Gᶜ) + u.excluded v G + u.flag v G

/-- The bad probabilities, the exceptional information density and
the flag all use the same true distribution of the original answers. -/
theorem charge (e : Exclusion L Z D A E) (X : ℝ)
    (h : (∫ p in E, gain β ν X U L P Z D A p ∂Magnetic.law ν X A) ≤ b) :
    let μ := Magnetic.law ν X A
    Integrable (s.overhead E X) μ ∧ (∫ p, s.overhead E X p ∂μ) ≤ b + 5 * μ.real E := by
  intro μ
  let u := s.after.prior X
  let v := s.before.prior X
  let G := good E Z
  obtain ⟨i₁,h₁⟩ := (Exclusion.probability (e.mono subset_union_left)) s.after X
  obtain ⟨i₂,h₂⟩ := (Exclusion.probability e) s.before X
  obtain ⟨i₃,h₃⟩ := (Exclusion.excluded e) s.before s.after X
  obtain ⟨i₄,h₄⟩ := (Exclusion.flag e) s.before s.after X
  have i₅ : Integrable
      (fun p => 2 * ((u p).share (G p)ᶜ + (v p).share (G p)ᶜ)) μ := (i₁.add i₂).const_mul _
  have i₆ : Integrable
      (fun p => 2 * ((u p).share (G p)ᶜ + (v p).share (G p)ᶜ) +
        (u p).excluded (v p) (G p)) μ := i₅.add i₃
  refine ⟨i₆.add i₄, ?_⟩
  dsimp only [overhead]
  rw [integral_add i₆ i₄, integral_add i₅ i₃, integral_const_mul, integral_add i₁ i₂,
    h₁, h₂, h₃]
  unfold μ
  linarith only [h₄, h]

end Frame

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
