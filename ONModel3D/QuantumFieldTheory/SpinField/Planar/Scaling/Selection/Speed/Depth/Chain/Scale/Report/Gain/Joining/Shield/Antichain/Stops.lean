module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Occupy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Upper

/-! Use the actual test on the node vector in both integrals.
The comparison retains each row at its own height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

def stops (A : Finset L.Index) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (z : ↥L.nodes → B) (i : ↥A) := z (ha i.val i.property).choose

theorem stop_eq (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z) (y : L.Index → B) :
    A.restrict y = stops A ha (fun i => y (.inr i)) :=
  funext fun i => congrArg y (ha i.val i.property).choose_spec

variable [MeasurableSpace Ω] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : ProbabilityMeasure Ω) (P : Sensor Ω (Word B m)) (H : Word B m → Law B)
    (K : Rules B m) (p : Experiment.PricesAt B m L.leaf)

def markedValue (μ : ProbabilityMeasure Ω) (P : Sensor Ω (Word B m))
    (H : Word B m → Law B) (K : Rules B m) (p : Experiment.PricesAt B m L.leaf)
    (f : (↥L.nodes → B) → ℝ) :=
  response (L := L) μ P p.factor H K f / response (L := L) μ P p.factor H K (fun _ => 1)

def bareValue (μ : ProbabilityMeasure Ω) (P : Sensor Ω (Word B m))
    (H : Word B m → Law B) (f : (↥L.nodes → B) → ℝ) :=
  response (L := L) μ P (fun _ _ => 1) H (fun _ _ => H) f /
    response (L := L) μ P (fun _ _ => 1) H (fun _ _ => H) (fun _ => 1)

theorem marked_eq (f : (↥L.nodes → B) → ℝ) :
    value (L := L) (entries (P.draw μ) L.leaf) (fun i => topRule H K i.val)
      (fun y => rawCost p (Subset.refl _) y * f (fun i => y (.inr i))) =
      response μ P p.factor H K f := unroll μ P _ H K f

theorem bare_eq (f : (↥L.nodes → B) → ℝ) :
    value (L := L) (entries (P.draw μ) L.leaf) (fun _ => H)
      (fun y => f (fun i => y (.inr i))) =
      response μ P (fun _ _ => 1) H (fun _ _ => H) f := by
  have he : (fun i : ↥L.nodes => topRule H (fun _ _ => H) i.val) = fun _ => H := by
    funext i
    rcases i with ⟨⟨_|j,v⟩,hv⟩ <;> rfl
  simpa only [he,prod_const_one,one_mul] using unroll μ P (fun _ _ => 1) H (fun _ _ => H) f

theorem compare_upper (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z) {δ χ : ℝ}
    (hu : ∀ g : (↥A → B) → ℝ, (∀ x, g x ∈ Set.Icc 0 1) →
      let f := g ∘ stops A ha
      let z := bareValue μ P H f
      |markedValue μ P H K p f - z| ≤ δ * z^χ) :
    Upper (L := L) H (entries (P.draw μ) L.leaf) (fun i => topRule H K i.val)
      p (Subset.refl _) A δ χ := by
  intro g hg
  have hh := hu g hg
  dsimp only [markedValue,bareValue] at hh
  simp only [← marked_eq,← bare_eq,mul_one,Function.comp_apply] at hh
  simp only [stop_eq ha]
  exact hh

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
