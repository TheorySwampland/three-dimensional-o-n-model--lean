module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Resume

/-! One replacement before restoring the omitted Gaussian labels. -/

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


open Magnetic (Entry Inside labels localH)
open scoped Real

variable {F : Finset Entry} {Q : Finset Site} {j : Tag} {E : Set Sample} {a C b : ℝ}
    {Y : Panel}

/-- Both wall cuts in the local information table. The omitted white
panels can then be restored separately or jointly. -/
theorem Frame.project (s : Frame ν U P L Z D A) (w : Screen U P Z A) (r : Screen U P Q A)
    (e : Exclusion L Z D A E) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A)
    (hf : Inside r.V F)
    (hg : ∀ᵐ p ∂Magnetic.law ν X A, Compares ν X U L Z Q D A j E a p)
    (hcost : Integrable (s.overhead E X) (Magnetic.law ν X A) ∧
      (∫ p, s.overhead E X p ∂Magnetic.law ν X A) ≤ b) :
    Comparison (localH ν X U) (Magnetic.old (truth P)) (labels (White.labels L D) A)
      F (Magnetic.fresh {j}) (Magnetic.old (truth Z)) a b := by
  let Y : Panel := ⟨∅, fun _ => 0⟩
  have hy : UniqueCFT.Entropy.cmi (localH ν X U) (Magnetic.old (truth P))
      (labels (White.labels L D) A ∪ F) (Magnetic.old Y.read) ≤ 0 := by
    simp [Y,UniqueCFT.Entropy.cmi,Magnetic.old,Panel.read]
  simpa only [Y,Panel.read,image_empty,Magnetic.old,union_empty,add_zero] using
    s.resume w r e ha hb hq hi hj hn hf hg hcost Y hy

/-- A single replacement with a white panel in the original budget. -/
theorem Background.replace (s : Background ν U J P W L Z D A Y)
    (w : Screen U P Z A) (r : Screen U P Q A)
    (e : Exclusion L Z D A E) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A)
    (hf : Inside r.V F)
    (hg : ∀ᵐ p ∂Magnetic.law ν X A, Compares ν X U L Z Q D A j E a p)
    (hc : 0 ≤ C)
    (h : ∀ B : Set White.Sample, (∫ q in B, max (Centered.increment ν X U J P W Y q) 0
      ∂White.law ν X) ≤ C * √((White.law ν X).real B))
    (he : (Magnetic.law ν X A).real E ≤ 1/25) :
    Comparison (localH ν X U) (Magnetic.old (truth P)) (labels (White.labels L D) A)
      F (Magnetic.fresh {j}) (Magnetic.old (truth Z)) a
      ((C + 5) * √((Magnetic.law ν X A).real E)) :=
  s.frame.project w r e ha hb hq hi hj hn hf hg (s.charge e X hc h he)

/-- A single replacement with an initial true-angle budget. -/
theorem Setting.replace (s : Setting ν U J P W L Z D A)
    (w : Screen U P Z A) (r : Screen U P Q A)
    (e : Exclusion L Z D A E) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A)
    (hf : Inside r.V F)
    (hg : ∀ᵐ p ∂Magnetic.law ν X A, Compares ν X U L Z Q D A j E a p)
    (hc : 0 ≤ C)
    (h : ∀ B : Set Channel.Field,
      (∫ σ in B, max (increment ν J P W σ) 0 ∂ν.toMeasure) ≤ C * √(ν.toMeasure.real B))
    (he : (Magnetic.law ν X A).real E ≤ 1/25) :
    Comparison (localH ν X U) (Magnetic.old (truth P)) (labels (White.labels L D) A)
      F (Magnetic.fresh {j}) (Magnetic.old (truth Z)) a
      ((C + 3) * √((Magnetic.law ν X A).real E)) :=
  s.frame.project w r e ha hb hq hi hj hn hf hg (s.charge_small e X hc h he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
