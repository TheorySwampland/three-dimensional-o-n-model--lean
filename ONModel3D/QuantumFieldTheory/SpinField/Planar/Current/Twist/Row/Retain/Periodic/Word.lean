module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Periodic.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Periodic.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Strong

/-! An arbitrary positive tolerance for all bounded-length local
words, simultaneously over all translations. Neutral words also
satisfy a relative upper estimate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic

open Filter StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open NonGaussian Bridge Bridge.Arm
open Relative.Weak (State)
open Dipole (corr)
open Prediction (region mem_region)
open Region (place)
open Label.Periodic (table_labels eventual_word word_labels simultaneous)

variable {P : Side} {o : Cube P} {s m : ℕ} {A : Finset Site} {δ : ℝ}

structure Reading (o : Cube P) (δ : ℝ) (p : XY.Charge Site) : Prop where
  error : |(State.ofGraph (Region.graph P) 1 (place o)).read p - corr law p| ≤ δ
  relative : 0 < corr law p →
    (State.ofGraph (Region.graph P) 1 (place o)).read p ≤ (1+δ) * corr law p

def Uniform (o : Cube P) (A : Finset Site) (m : ℕ) (δ : ℝ) : Prop :=
  ∀ X : List Site, X.length ≤ m → (∀ x ∈ X, x ∈ A) →
    ∀ Y : List Site, Y.length ≤ m → (∀ y ∈ Y, y ∈ A) → Reading o δ (labels X / labels Y)

theorem Reading.upper {p : XY.Charge Site} (h : Reading o δ p) {q : Cube P → ℝ} (hq : q ≤ 1) :
    (State.ofGraph (Region.graph P) q (place o)).read p ≤ corr law p + δ := by
  refine (Mark.reading_mono _ hq _ _).trans ?_
  rw [add_comm]
  exact sub_le_iff_le_add.mp (abs_le.mp h.error).2

theorem word (X Y : List Site) (hd : 0 < δ) :
    ∀ᶠ P : Side in atTop, ∀ o : Cube P, Reading o δ (labels X / labels Y) := by
  let p := labels X / labels Y
  let a := corr law p
  let e := if 0 < a then min δ (δ*a) else δ
  have he : 0 < e := by unfold e; split <;> positivity
  have ht : Decay.Growth.table 0 1 law X Y < a + e := by
    rw [table_labels]
    exact lt_add_of_pos_right _ he
  filter_upwards [eventual_word X Y ht,full_lower ((local_labels X).div (local_labels Y)) hd]
    with P hP hL o
  have hu : (State.ofGraph (Region.graph P) 1 (place o)).read p ≤ a + e := by
    simp only [State.ofGraph,p,map_div,relabel_labels,Bridge.Graph.weaken_one,
      ← word_labels]
    exact hP o
  have hle : e ≤ δ := by unfold e; split; exact min_le_left _ _; exact le_rfl
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [hL o]
  · exact sub_le_iff_le_add.mpr (hu.trans ((add_le_add le_rfl hle).trans_eq (add_comm _ _)))
  intro hp
  have hh : e ≤ δ*a := by unfold e; rw [ite_eq_left hp]; exact min_le_right _ _
  rw [add_mul,one_mul]
  exact hu.trans (add_le_add le_rfl hh)

theorem local_words (V : Finset Site) (m : ℕ) (hd : 0 < δ) :
    ∀ᶠ P : Side in atTop, ∀ o : Cube P, Uniform o V m δ := by
  have h : ∀ᶠ P : Side in atTop, ∀ X : List Site, X.length ≤ m → (∀ x ∈ X, x ∈ V) →
      ∀ Y : List Site, Y.length ≤ m → (∀ y ∈ Y, y ∈ V) →
        ∀ o : Cube P, Reading o δ (labels X / labels Y) := by
    apply simultaneous
    intro X
    apply simultaneous
    exact fun Y => word X Y hd
  filter_upwards [h] with P hP o X hx hX Y hy hY
  exact hP X hx hX Y hy hY o

/-- The threshold is independent of the chart center on the lattice,
the chart origin on the torus and the full list of labels. -/
theorem words (s m : ℕ) (hd : 0 < δ) :
    ∀ᶠ P : Side in atTop, ∀ o : Cube P, ∀ z : Site, Uniform o (region z s) m δ := by
  filter_upwards [local_words (box s) m hd] with P hP o z X hx hX Y hy hY
  let f := fun x : Site => -z+x
  have hm (L : List Site) (h : ∀ x ∈ L, x ∈ region z s) :
      ∀ x ∈ L.map f, x ∈ box s := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    rw [show f x = x-z by unfold f; abel]
    exact mem_region.mp (h x hx)
  have h := hP (place o z) (X.map f) (by simpa only [List.length_map] using hx) (hm _ hX) (Y.map f) (by simpa only [List.length_map] using hy) (hm _ hY)
  rw [← relabel_labels,← relabel_labels,← map_div] at h
  obtain ⟨hh,ht⟩ := h
  unfold f at hh ht
  rw [recenter,translate] at hh ht
  exact ⟨hh,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic
