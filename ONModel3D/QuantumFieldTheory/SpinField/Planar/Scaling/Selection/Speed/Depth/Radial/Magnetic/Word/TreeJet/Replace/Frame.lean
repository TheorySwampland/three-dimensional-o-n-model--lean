module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Error

/-! Collect the displaced leg estimates on a single template of arbitrary finite length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open StatisticalMechanics (move)
open Meet.Marker (word mix rest)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}

variable {I : Type} {s a : Finset I} {i : I} {f g : I → Observable}

variable {z : I → Site} {l : I → ℕ}

structure Frame (μ : ProbabilityMeasure Ω) (z : I → Site) (l : I → ℕ)
    (f g : I → Observable) (D η : ℝ) : Prop where
  leg : ∀ i, Leg μ (f i) (g i) (l i) D η
  apart : ∀ i j, i ≠ j → Disjoint (tile z l i) (tile z l j)

variable (h : Frame μ z l f g D η)
include h


theorem Frame.original : Factors l f := ⟨fun i => (h.leg i).original,fun i => (h.leg i).inner⟩

theorem Frame.surrogate : Factors l g := ⟨fun i => (h.leg i).bound,fun i => (h.leg i).outer⟩

theorem Frame.cap (i : I) (σ : Ω) : |projected z l f i σ| ≤ D := (h.leg i).cap _

theorem Frame.bounded (i : I) (σ : Ω) : |projected z l g i σ| ≤ D := (h.leg i).projected _

theorem Frame.difference (s : Finset I) :
    IsBoundedObservable (word s (localize z f) - word s (localize z g)) :=
  (word_bounded (fun i _ => h.original.local_bounded z i)).sub
    (word_bounded (fun i _ => h.surrogate.local_bounded z i))

theorem Frame.inside (s : Finset I) (hn : ∀ i, tile z l i ⊆ box n) :
    DependsOn (word s (localize z f) - word s (localize z g)) (box n : Set Site) := by
  intro σ τ he
  exact congrArg₂ (· - ·)
    (prod_congr rfl (fun i _ => (shift_dependsOn (h.leg i).inner (z i)).mono
      (coe_subset.mpr (hn i)) he))
    (prod_congr rfl (fun i _ => (shift_dependsOn (h.leg i).outer (z i)).mono
      (coe_subset.mpr (hn i)) he))

theorem Frame.split {ν : ProbabilityMeasure Ω} (s : Finset I) (hb : IsBoundedObservable H) :
    (∫ σ, (word s (localize z f) - word s (localize z g)) σ * H σ ∂ν.toMeasure) =
    (∫ σ, word s (localize z f) σ * H σ ∂ν.toMeasure) -
      (∫ σ, word s (localize z g) σ * H σ ∂ν.toMeasure) := by
  simp only [Pi.sub_apply,sub_mul]
  exact integral_sub (((word_bounded fun i _ => h.original.local_bounded z i).mul hb).integrable ν)
    (((word_bounded fun i _ => h.surrogate.local_bounded z i).mul hb).integrable ν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
