module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Selection.Level

/-! The public draw and the private first failures determine the exact
angle record and the answer table during a partially processed level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}
    (ω : t.Ω U)

def active (i : ℕ) (z : t.Stops U) := t.selected ω ∩ t.alive i z

def safe (i : ℕ) : Set (t.Stops U) :=
  {z | ∀ j ≤ i, ∀ a ∈ t.active ω j z, ∀ b ∈ t.active ω j z, a ≠ b →
    t.parent (location t.r ω a) j ≠ t.parent (location t.r ω b) j}

def exactAt (i : ℕ) (S : Finset ↥(t.B U)) (z : t.Stops U) :=
  ((t.active ω i z \ S).biUnion fun a => t.child (location t.r ω a) i) ∪
    ((t.active ω (i+1) z ∩ S).biUnion fun a => t.parent (location t.r ω a) i)

def deposit (i : ℕ) (S : Finset ↥(t.B U)) (z : t.Stops U) (J : Finset (Site × ℕ)) :=
  (J.filter fun p => ∀ b ∈ t.active ω i z ∩ S, p.1 ∉ t.parent (location t.r ω b) i) ∪
    (((t.active ω i z ∩ S) \ t.active ω (i+1) z).image fun a => (location t.r ω a,i))

def prior (z : t.Stops U) : ℕ → Finset (Site × ℕ)
  | 0 => ∅
  | i+1 => t.deposit ω i (t.selected ω) z (prior z i)

def issued (i : ℕ) (S : Finset ↥(t.B U)) (z : t.Stops U) :=
  t.deposit ω i S z (t.prior ω z i)

variable {i j : ℕ} {z : t.Stops U} {a : ↥(t.B U)}

theorem mem_active : a ∈ t.active ω i z ↔ a ∈ t.selected ω ∧ i ≤ (z a).val := by
  rw [active,mem_inter,t.mem_alive]

theorem active_mono (h : i ≤ j) : t.active ω j z ⊆ t.active ω i z :=
  inter_subset_inter (Subset.refl _) (t.alive_mono z h)

theorem active_selected (i : ℕ) (z : t.Stops U) : t.active ω i z ⊆ t.selected ω :=
  inter_subset_left

theorem safe_adapted (i : ℕ) : t.Adapted i (t.safe ω i) := by
  intro z w he
  unfold safe
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun j => forall_congr' fun hj => by rw [active,active,he j hj]

theorem safe_mono (h : j ≤ i) (hz : z ∈ t.safe ω i) : z ∈ t.safe ω j :=
  fun k hk => hz k (hk.trans h)

theorem exact_empty (i : ℕ) (z : t.Stops U) :
    t.exactAt ω i ∅ z = (t.active ω i z).biUnion fun a => t.child (location t.r ω a) i := by
  simp [exactAt]

theorem exact_zero (z : t.Stops U) : t.exactAt ω 0 ∅ z = t.A U ω := by
  rw [exact_empty,active,t.alive_zero,inter_univ]
  rfl

theorem exact_done (i : ℕ) (z : t.Stops U) :
    t.exactAt ω i (t.selected ω) z = t.exactAt ω (i+1) ∅ z := by
  rw [exact_empty,exactAt,sdiff_eq_empty_iff_subset.mpr (t.active_selected ω i z),
    biUnion_empty,empty_union,inter_eq_left.mpr (t.active_selected ω (i+1) z)]
  rfl

theorem issued_empty (i : ℕ) (z : t.Stops U) :
    t.issued ω i ∅ z = t.prior ω z i := by simp [issued,deposit]

theorem issued_done (i : ℕ) (z : t.Stops U) :
    t.issued ω i (t.selected ω) z = t.issued ω (i+1) ∅ z := by
  rw [issued_empty,prior]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
