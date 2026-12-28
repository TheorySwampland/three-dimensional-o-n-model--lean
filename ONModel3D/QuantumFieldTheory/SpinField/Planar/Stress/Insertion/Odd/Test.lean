module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection.Symmetry

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! A word carrying each magnetic colour an even number of times is invariant
under the two internal sign changes. Its inversion difference decomposes into
three axial tests, without averaging the word over the whole internal group. -/
open NonGaussian Fixed Fixed.Construction
open Fixed.Construction.Displacement.Odd
open Fixed.Construction.Displacement.Report

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r L : ℕ}
    {B M q : ℝ}

structure Signs (r : ℕ) (X : Observable) : Prop where
  bounded : IsBoundedObservable X
  support : DependsOn X (box r : Set Site)
  invariant : ∀ O ∈ Parity.signs, ∀ σ τ : SpinConfiguration 2,
    (∀ x, (τ x).val = O (σ x).val) → X τ = X σ

def reflect (X : Observable) : Observable := fun σ => X (σ ∘ Neg.neg)

theorem Signs.reindex (h : Signs r X) (u : Site → Site)
    (hu : ∀ x ∈ box r, u x ∈ box r) : Signs r (fun σ => X (σ ∘ u)) where
  bounded := h.bounded.reindex u
  support := fun _ _ he => h.support fun x hx => he _ (hu x hx)
  invariant O hO σ τ hστ := h.invariant O hO (σ ∘ u) (τ ∘ u) (fun _ => hστ _)

theorem Signs.reflected (h : Signs r X) : Signs r (reflect X) :=
  h.reindex _ (fun _ ha => by simpa using Parity.full.mem ha)

theorem Signs.flipped (h : Signs r X) (i : Fin 3) :
    Signs r (Displacement.Report.flip i X) :=
  h.reindex _ (fun _ ha => (Parity.axial i).mem ha)

theorem Signs.axial (h : Signs r X) (i : Fin 3) :
    Test r (X - Displacement.Report.flip i X) (.axial i) := by
  have hf := h.flipped i
  refine ⟨h.bounded.sub hf.bounded, ?_, ?_, ?_⟩
  · exact fun _ _ he => congrArg₂ (· - ·) (h.support he) (hf.support he)
  · exact fun O hO σ τ he => congrArg₂ (· - ·) (h.invariant O hO σ τ he)
      (hf.invariant O hO σ τ he)
  · intro σ
    have he : (σ ∘ (Parity.axial i).point) ∘ (Parity.axial i).point = σ :=
      funext fun x => congrArg σ ((Parity.axial i).involutive x)
    simp only [Pi.sub_apply, Displacement.Report.flip, he, neg_sub]

theorem Signs.axial_le (h : Signs r X) (hw : WallPower q B r (.axial 0))
    (i : Fin 3) (hM : 0 < M) (hb : ∀ σ, |X σ| ≤ M) (hl : 2*r ≤ L) :
    prediction (X - Displacement.Report.flip i X) L ≤ bound B q r L (2*M) := by
  rw [← rotate_prediction i]
  refine hw _ (rotate_test i (h.axial i)) (2*M) (by positivity) ?_ L hl
  intro σ
  change |X (σ ∘ swap i) - X ((σ ∘ swap i) ∘ (Parity.axial i).point)| ≤ _
  rw [two_mul]
  exact (abs_sub ..).trans (add_le_add (hb _) (hb _))

theorem Signs.prediction_le (h : Signs r X) (hw : WallPower q B r (.axial 0))
    (hM : 0 < M) (hb : ∀ σ, |X σ| ≤ M) (hl : 2*r ≤ L) :
    prediction (X - reflect X) L ≤ 6 * bound B q r L M := by
  have h₁ := h.flipped 0
  have h₂ := h₁.flipped 1
  have b₀ := (h.axial 0).bounded
  have b₁ := (h₁.axial 1).bounded
  have b₂ := (h₂.axial 2).bounded
  have he := (prediction_add_le (b₀.add b₁) b₂ L).trans (add_le_add
    ((prediction_add_le b₀ b₁ L).trans (add_le_add (h.axial_le hw 0 hM hb hl)
      (h₁.axial_le hw 1 hM (fun _ => hb _) hl)))
    (h₂.axial_le hw 2 hM (fun _ => hb _) hl))
  have hf : Displacement.Report.flip 2 (Displacement.Report.flip 1
      (Displacement.Report.flip 0 X)) = reflect X := by
    funext σ
    apply congrArg X
    funext x
    apply congrArg σ
    funext j
    fin_cases j <;> simp [Parity.point,Parity.axial]
  rw [hf,sub_add_sub_cancel,sub_add_sub_cancel] at he
  unfold bound at he ⊢
  linarith only [he]

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
