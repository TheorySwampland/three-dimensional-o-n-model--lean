module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Factorization

/-! The actual continuous prior of a fresh true wall, in every row. -/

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

variable (β) in
/-- A history before and after revealing the wall. All its noisy
entries are kept fixed when the wall coordinates are refreshed. -/
structure History (ν : Channel.State) (U L Z : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) : Prop where
  window : ResamplesWindow β U ν
  inside : L ⊆ U
  next : Z ⊆ U \ L
  white : ∀ i ∈ D, i.1 ∈ U
  trial : ∀ j ∈ A, j.2.1 ⊆ U

namespace History
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.History

variable (h : History β ν U L Z D A)

include h

theorem fixed : Disjoint Z L := disjoint_left.mpr fun _ hz => (mem_sdiff.mp (h.next hz)).2

theorem enlarged : L ∪ Z ⊆ U := union_subset h.inside (h.next.trans sdiff_subset)

def prior (v : History β ν U L Z D A) (X : ℝ) (p : Magnetic.Sample) : Prior (reference 2 Z) where
  d := Magnetic.nextDensity β ν X U L D A p Z
  cont := Magnetic.nextDensity_continuous ..
  pos _ := Magnetic.nextDensity_pos ..
  mass := Magnetic.nextDensity_mass ν X U L D A p v.next

theorem prior_eq (X : ℝ) (p : Magnetic.Sample) (z : Pattern 2 Z) :
    (h.prior X p).d z = Magnetic.nextDensity β ν X U L D A p Z z := rfl

theorem prior_on (X : ℝ) (y : Pattern 2 Z) :
    Magnetic.On L D A (fun p => (h.prior X p).d y) := by
  intro p q hs hn hm
  exact congrArg₂ (· / ·)
    (Magnetic.density_on ν X (L ∪ Z) h.white h.trial (Magnetic.fill Z (p,y))
      (Magnetic.fill Z (q,y)) (fill_union hs y) hn hm)
    (Magnetic.density_on ν X L h.white h.trial p q hs hn hm)

theorem prior_measurable (X : ℝ) :
    Measurable (fun p : Magnetic.Sample × Pattern 2 Z => (h.prior X p.1).d p.2) :=
  ((Magnetic.measurable_density ..).comp (Magnetic.measurable_fill Z)).div
    ((Magnetic.measurable_density ..).comp measurable_fst)

theorem average (X : ℝ) {f : Magnetic.Sample → ℝ} (hf : Measurable f) (hu : Magnetic.On (L ∪ Z) D A f)
    (hi : Integrable f (Magnetic.law ν X A)) :
    let g := fun p => ∫ z, f (Magnetic.fill Z (p,z)) * (h.prior X p).d z ∂reference 2 Z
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
  have hr (p : Magnetic.Sample) (z : Pattern 2 Z) :=
    Magnetic.ratio_truth (β := β) ν X U L Z D A p z
  dsimp only at hr
  have hs : (F ∪ E).toRight = A := by rw [he, Magnetic.labels_right]
  simp only [F,E] at hs
  simp only [E, hr, hs, Magnetic.labels_right] at ha
  exact ha

end History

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

variable (β) in
/-- The wall information density for the history including every
current exact, Gaussian and magnetic reading. -/
def gain (ν : Channel.State) (X : ℝ) (U L P Z : Finset Site) (D : Finset White.Tag)
    (A : Finset Magnetic.Tag) :=
  Magnetic.logChange β ν X U (Magnetic.old (truth P)) (Magnetic.labels (White.labels L D) A)
    (Magnetic.old (truth Z))

theorem gain_measurable (ν : Channel.State) (X : ℝ) (U L P Z : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) : Measurable (gain β ν X U L P Z D A) :=
  Magnetic.change_measurable ..

theorem gain_integrable (ν : Channel.State) (X : ℝ) (U L P Z : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) :
    Integrable (gain β ν X U L P Z D A) (Magnetic.law ν X A) :=
  Magnetic.change_integrable ..

namespace History
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.History

variable (h : History β ν U L Z D A) (h' : History β ν U (L ∪ P) Z D A)
include h h'

theorem gain_on (X : ℝ) : Magnetic.On (L ∪ P ∪ Z) D A (gain β ν X U L P Z D A) := by
  have hs : P ⊆ U := subset_union_right.trans h'.inside
  have hg := Magnetic.change_uses (β := β) ν X (Magnetic.inside_truth.mpr hs)
    (Magnetic.inside_record h.inside h.white h.trial)
    (Magnetic.inside_truth.mpr (h.next.trans sdiff_subset))
  rw [Magnetic.truth_record, union_comm, Magnetic.truth_record] at hg
  exact Magnetic.on_iff.mpr hg

theorem gain_fill (X : ℝ) (p : Magnetic.Sample) (z : Pattern 2 Z) :
    gain β ν X U L P Z D A (Magnetic.fill Z (p,z)) =
      Real.log ((h'.prior X p).d z / (h.prior X p).d z) := by
  rw [gain, Magnetic.logChange, Magnetic.truth_record,
    Magnetic.conditional_fill ν X h.white h.trial h'.fixed,
    Magnetic.conditional_fill ν X h.white h.trial h.fixed]
  rfl

end History

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
