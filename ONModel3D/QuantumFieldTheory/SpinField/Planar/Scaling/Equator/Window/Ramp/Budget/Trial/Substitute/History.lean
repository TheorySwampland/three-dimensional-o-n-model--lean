module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Refresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Prior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Ratio

/-! The actual continuous prior of a fresh true wall. Conditioning it
does not vary the old magnetic answers or Gaussian readings. -/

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

/-- A history before and after revealing the wall. All its noisy
entries are kept fixed when the wall coordinates are refreshed. -/
structure History (ν : Channel.State) (U L Z : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) : Prop where
  window : ResamplesWindow betaChi U ν
  inside : L ⊆ U
  next : Z ⊆ U \ L
  white : ∀ i ∈ D, i.1 ∈ U
  trial : ∀ j ∈ A, j.2.1 ⊆ U

namespace History

variable (h : History ν U L Z D A)

include h

theorem fixed : Disjoint Z L := disjoint_left.mpr fun _ hz => (mem_sdiff.mp (h.next hz)).2

theorem enlarged : L ∪ Z ⊆ U := union_subset h.inside (h.next.trans sdiff_subset)

def prior (v : History ν U L Z D A) (X : ℝ) (p : Sample) : Prior (reference 2 Z) where
  d := Magnetic.nextDensity ν X U L D A p Z
  cont := Magnetic.nextDensity_continuous ..
  pos _ := Magnetic.nextDensity_pos ..
  mass := Magnetic.nextDensity_mass ν X U L D A p v.next

theorem prior_eq (X : ℝ) (p : Sample) (z : Pattern 2 Z) :
    (h.prior X p).d z = Magnetic.nextDensity ν X U L D A p Z z := rfl

theorem prior_on (X : ℝ) (y : Pattern 2 Z) :
    On L D A (fun p => (h.prior X p).d y) := by
  intro p q hs hn hm
  exact congrArg₂ (· / ·)
    (Magnetic.density_on ν X (L ∪ Z) h.white h.trial (fill Z (p,y))
      (fill Z (q,y)) (fill_union hs y) hn hm)
    (Magnetic.density_on ν X L h.white h.trial p q hs hn hm)

theorem prior_measurable (X : ℝ) :
    Measurable (fun p : Sample × Pattern 2 Z => (h.prior X p.1).d p.2) :=
  ((Magnetic.measurable_density ..).comp (Magnetic.measurable_fill Z)).div
    ((Magnetic.measurable_density ..).comp measurable_fst)

theorem average (X : ℝ) {f : Sample → ℝ} (hf : Measurable f) (hu : On (L ∪ Z) D A f)
    (hi : Integrable f (Magnetic.law ν X A)) :
    let g := fun p => ∫ z, f (fill Z (p,z)) * (h.prior X p).d z ∂reference 2 Z
    Integrable g (Magnetic.law ν X A) ∧
      (∫ p, g p ∂Magnetic.law ν X A) = ∫ p, f p ∂Magnetic.law ν X A := by
  let F := Magnetic.labels (White.labels L D) A
  let E := Magnetic.old (truth Z)
  have h₁ := Magnetic.inside_record h.inside h.white h.trial
  have h₂ : Magnetic.Inside U E := Magnetic.inside_truth.mpr (h.next.trans sdiff_subset)
  have he : F ∪ E = Magnetic.labels (White.labels (L ∪ Z) D) A :=
    (union_comm _ _).trans (Magnetic.truth_record ..)
  have hu' : Dual.Uses Magnetic.same (F ∪ E) f := he.symm ▸ Magnetic.on_iff.mp hu
  have hi' : Integrable f (Magnetic.law ν X (F ∪ E).toRight) := by
    rw [he, Magnetic.labels_right]
    exact hi
  have ha := Magnetic.average h.window h₁ (h₁.union h₂) (Magnetic.refresh_fill Z)
    (Magnetic.refines_truth F Z) hf hu' hi'
  dsimp only at ha
  have hr (p : Sample) (z : Pattern 2 Z) :=
    Magnetic.ratio_truth ν X U L Z D A p z
  dsimp only at hr
  have hs : (F ∪ E).toRight = A := by rw [he, Magnetic.labels_right]
  simp only [F,E] at hs
  simp only [E, hr, hs, Magnetic.labels_right] at ha
  exact ha

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
