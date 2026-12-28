module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Toll
import Mathlib.Tactic.Linarith

/-! Aggregating the exact costs of a posterior exclusion. A single
square-root bound on events of the original field is sufficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}

open scoped Real

/-- The two posterior histories in a comparison. The old white
panel may extend outside the windows used by the new experiment. -/
structure Frame (ν : Channel.State) (U P L Z : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) : Prop where
  region : LayerBridge.Surface.InRegion betaChi U ν
  target : P ⊆ U
  before : History ν U L Z D A
  after : History ν U (L ∪ P) Z D A

theorem Setting.frame (s : Setting ν U J P W L Z D A) : Frame ν U P L Z D A :=
  ⟨s.region,s.target,s.before,s.after⟩

namespace Frame

variable (s : Frame ν U P L Z D A) {E : Set Sample} {b : ℝ}
include s

theorem history : L ⊆ U := s.before.inside

/-- Per-history overhead from conditioning on the good subset. -/
def overhead (r : Frame ν U P L Z D A) (E : Set Sample) (X : ℝ) (p : Sample) : ℝ :=
  let u := r.after.prior X p
  let v := r.before.prior X p
  let G := good E Z p
  2 * (u.share Gᶜ + v.share Gᶜ) + u.excluded v G + u.flag v G

/-- The bad probabilities, the exceptional information density and
the flag all use the same true distribution of the original answers. -/
theorem charge (e : Exclusion L Z D A E) (X : ℝ)
    (h : (∫ p in E, gain ν X U L P Z D A p ∂Magnetic.law ν X A) ≤ b) :
    let μ := Magnetic.law ν X A
    Integrable (s.overhead E X) μ ∧ (∫ p, s.overhead E X p ∂μ) ≤ b + 5 * μ.real E := by
  intro μ
  let u := s.after.prior X
  let v := s.before.prior X
  let G := good E Z
  obtain ⟨i₁,h₁⟩ := (e.mono subset_union_left).probability s.after X
  obtain ⟨i₂,h₂⟩ := e.probability s.before X
  obtain ⟨i₃,h₃⟩ := e.excluded s.before s.after X
  obtain ⟨i₄,h₄⟩ := e.flag s.before s.after X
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

namespace Setting

variable (s : Setting ν U J P W L Z D A) {E : Set Sample} {C : ℝ}
include s

/-- Per-history overhead from conditioning on the good subset. -/
def overhead (r : Setting ν U J P W L Z D A) (E : Set Sample) (X : ℝ) (p : Sample) : ℝ :=
  r.frame.overhead E X p

theorem charge (e : Exclusion L Z D A E) (X : ℝ) (hc : 0 ≤ C)
    (h : ∀ B : Set Channel.Field, (∫ σ in B, max (increment ν J P W σ) 0
        ∂ν.toMeasure) ≤ C * √(ν.toMeasure.real B)) :
    let μ := Magnetic.law ν X A
    Integrable (s.overhead E X) μ ∧
      (∫ p, s.overhead E X p ∂μ) ≤ (C + 2) * √(μ.real E) + 5 * μ.real E := by
  exact s.frame.charge e X (s.event X hc h E)

/-- At sufficiently small bad probability this has exactly the
square-root form of the true-window budget. -/
theorem charge_small (e : Exclusion L Z D A E) (X : ℝ) (hc : 0 ≤ C)
    (h : ∀ B : Set Channel.Field, (∫ σ in B, max (increment ν J P W σ) 0
        ∂ν.toMeasure) ≤ C * √(ν.toMeasure.real B))
    (he : (Magnetic.law ν X A).real E ≤ 1/25) :
    Integrable (s.overhead E X) (Magnetic.law ν X A) ∧
      (∫ p, s.overhead E X p ∂Magnetic.law ν X A) ≤
      (C + 3) * √((Magnetic.law ν X A).real E) := by
  obtain ⟨hi,ht⟩ := s.charge e X hc h
  have hx : 0 ≤ (Magnetic.law ν X A).real E := measureReal_nonneg
  have hs : 5 * (Magnetic.law ν X A).real E ≤ √((Magnetic.law ν X A).real E) :=
    (Real.le_sqrt (by positivity) hx).mpr (by linarith only [mul_le_mul_of_nonneg_left he hx])
  exact ⟨hi, by linarith only [ht, hs]⟩

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
