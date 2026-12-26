module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Partition.Factor

/-! The shared fine data can be read from either side alone. Extend this reading by zero
outside the set of realized side configurations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Block

open Finset
open MeasureTheory
open Price (mem_coarse factor)
open Price renaming coarse → cutTo
open Mixed (mass bill Fixed)

variable {ι : Type} [DecidableEq ι] {D A C : Finset ι}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B Y : ℝ} {W n : ℕ}

variable {α : Type} {Z : Finset α} {x : α → ι → Site}

/-- Fine coordinates, padded by zero off the active noncoarse set. -/
def common (D C : Finset ι) (y : ι → Site) : ι → Site :=
  fun i => if i ∈ D ∧ i ∉ C then y i else 0

/-- The positions on the specified side determine every active fine position. -/
def Determines (D A C : Finset ι) (Z : Finset α) (x : α → ι → Site) : Prop :=
  ∀ z ∈ Z, ∀ z' ∈ Z, (∀ i ∈ D, i ∈ A → x z i = x z' i) →
    ∀ i ∈ D, i ∉ C → x z i = x z' i

open scoped Classical in
def read (D A C : Finset ι) (Z : Finset α) (x : α → ι → Site)
    (u : ↥(cutTo A D) → Site) : ι → Site :=
  if h : ∃ z ∈ Z, side D A (x z) = u then common D C (x h.choose) else 0

theorem side_equal {y y' : ι → Site} (h : side D A y = side D A y') :
    ∀ i ∈ D, i ∈ A → y i = y' i :=
  fun i hi ha => congrFun h ⟨⟨i,hi⟩,mem_coarse.2 ha⟩

theorem Determines.read_eq (h : Determines D A C Z x) {z : α} (hz : z ∈ Z) :
    read D A C Z x (side D A (x z)) = common D C (x z) := by
  have he : ∃ y ∈ Z, side D A (x y) = side D A (x z) := ⟨z,hz,rfl⟩
  rw [read, dite_eq_left he]
  funext i
  unfold common
  split
  · next hi => exact h _ he.choose_spec.1 _ hz (side_equal he.choose_spec.2) i hi.1 hi.2
  · rfl

theorem Determines.fixed (h : Determines D A C Z x) :
    Fixed (Z.image fun z => side D A (x z)) (read D A C Z x) (cutTo (cutTo C D) (cutTo A D)) := by
  intro u hu v hv he i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.1 hu
  obtain ⟨z',hz',rfl⟩ := mem_image.1 hv
  rw [h.read_eq hz, h.read_eq hz'] at he
  have hc : i.1.1 ∉ C := fun h₁ => hi (mem_coarse.2 (mem_coarse.2 h₁))
  change x z i.1.1 = x z' i.1.1
  simpa only [common, ite_eq_left (And.intro i.1.2 hc)] using congrFun he i.1.1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Block
end
