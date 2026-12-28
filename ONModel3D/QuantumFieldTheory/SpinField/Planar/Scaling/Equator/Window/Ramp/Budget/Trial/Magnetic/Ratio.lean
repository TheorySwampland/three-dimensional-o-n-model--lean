module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Change

/-! # Likelihood ratios at a prescribed new output -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable (ν : Channel.State) (X : ℝ) {U J Q : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {j : Tag}

theorem likelihood_labels (U J : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) (p : Sample) :
    likelihood ν X U (labels (White.labels J D) A) p = density ν X U J D A p := by
  have h₁ : (White.labels J D).toLeft = J := by
    ext i
    simp [White.labels]
  have h₂ : (White.labels J D).toRight = D := by
    ext ⟨i,v⟩
    simp [White.labels,truth]
  rw [likelihood,labels_left,labels_right,h₁,h₂]

theorem ratio_truth (U J Q : Finset Site) (D : Finset White.Tag) (A : Finset Tag)
    (p : Sample) (e : Pattern 2 Q) :
    let F := labels (White.labels J D) A
    likelihood ν X U (F ∪ old (truth Q)) (fill Q (p,e)) / likelihood ν X U F p =
      nextDensity ν X U J D A p Q e := by
  intro F
  unfold F
  rw [union_comm,truth_record,likelihood_labels]
  exact congrArg (_ / ·) (likelihood_labels ν X U J D A p)

theorem conditional_fill (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ k ∈ A, k.2.1 ⊆ U)
    (hq : Disjoint Q J) (p : Sample) (e : Pattern 2 Q) :
    conditional ν X U (labels (White.labels J D) A) (old (truth Q)) (fill Q (p,e)) =
      nextDensity ν X U J D A p Q e := by
  have he := density_on ν X J hd ha (fill Q (p,e)) p (fun i hi => by
    simp [fill,White.fill,fillRegion,disjoint_left.mp hq.symm hi]) (fun _ _ => rfl) (fun _ _ => rfl)
  rw [conditional,likelihood_labels,he,← likelihood_labels ν X U J D A p]
  exact ratio_truth ν X U J Q D A p e

theorem ratio_fresh (U J : Finset Site) (D : Finset White.Tag)
    (hn : j ∉ A) (p : Sample) (y : Relay.Bit) :
    let F := labels (White.labels J D) A
    likelihood ν X U (F ∪ fresh {j}) (replace j (p,y)) / likelihood ν X U F p =
      Relay.law (prediction ν X U J D A p j) y := by
  intro F
  have hu : F ∪ fresh {j} = labels (White.labels J D) (insert j A) := by
    unfold F
    rw [labels,labels,union_assoc,← fresh_union,union_comm A,singleton_union]
  unfold F at hu ⊢
  rw [hu,likelihood_labels,likelihood_labels]
  exact predict_replace ν X U J D hn p y

theorem conditional_replace (J : Finset Site) (hd : ∀ i ∈ D, i.1 ∈ U)
    (ha : ∀ k ∈ A, k.2.1 ⊆ U) (hn : j ∉ A) (p : Sample) (y : Relay.Bit) :
    conditional ν X U (labels (White.labels J D) A) (fresh {j}) (replace j (p,y)) =
      Relay.law (prediction ν X U J D A p j) y := by
  have he := density_on ν X J hd ha (replace j (p,y)) p (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i hi => Function.update_of_ne (show i ≠ j from fun e => hn (e ▸ hi)) _ _)
  rw [conditional,likelihood_labels,he,← likelihood_labels ν X U J D A p]
  exact ratio_fresh ν X U J D hn p y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
