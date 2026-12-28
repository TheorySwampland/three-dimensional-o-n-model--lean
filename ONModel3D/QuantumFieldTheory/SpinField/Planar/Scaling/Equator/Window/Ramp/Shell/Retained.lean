module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split a shell into the white observations that remain throughout
the comparison and the separate reports at candidate sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open scoped Classical
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)

variable {n B : ℕ} {M δ m : ℝ}
    (g : Problem n M δ m B) (i : Fin n) {u : Fin n → ℝ} {W : Finset Site}

def retained (u : Fin n → ℝ) (W : Finset Site) : Panel :=
  ⟨g.passed i.val ∪ (g.ring i \ W), (g.Y u).weight⟩

def active (u : Fin n → ℝ) (W : Finset Site) : Panel :=
  ⟨W, (g.Y u).weight⟩

theorem before : Disjoint (g.passed i.val) (g.ring i) :=
  disjoint_left.mpr fun _ hp hr => (mem_filter.mp hp).2 i le_rfl (mem_filter.mp hr).2

theorem fresh_current (u v : Fin n → ℝ) :
    ∀ j ∈ (g.seen i.val u).toRight, j.1 ∉ (g.current i v).support := by
  rw [g.seen_tags]
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact disjoint_left.mp (g.before i) hx

theorem retained_fits (hu : u ∈ cube (Fin n)) (W : Finset Site) :
    (g.retained i u W).Fits g.W (M * g.L) := by
  have hs : (g.retained i u W).support ⊆ g.S :=
    union_subset (filter_subset _ _) (sdiff_subset.trans (filter_subset _ _))
  exact ⟨hs.trans g.sin,fun x hx => g.motion.bound _ hu _ (hs hx)⟩

theorem active_fits (hu : u ∈ cube (Fin n)) (hw : W ⊆ g.ring i) :
    (g.active u W).Fits W (M * g.L) :=
  ⟨Subset.refl _,fun _ hx => g.motion.bound _ hu _ (mem_filter.mp (hw hx)).1⟩

theorem retained_disjoint (u : Fin n → ℝ) (hw : W ⊆ g.ring i) :
    Disjoint (g.retained i u W).support W :=
  disjoint_union_left.mpr ⟨(g.before i).mono_right hw,sdiff_disjoint⟩

theorem retained_read (u : Fin n → ℝ) (W : Finset Site) :
    truth g.J ∪ (g.retained i u W).read = g.seen i.val u ∪ (g.rest i u W).read := by
  simp only [retained,seen,panel,rest,Panel.read,image_union,union_assoc]

theorem split_support (u : Fin n → ℝ) (hw : W ⊆ g.ring i) :
    (g.retained i u W).support ∪ W = g.passed (i.val+1) := by
  rw [retained,g.extend,union_assoc,sdiff_union_of_subset hw]

theorem split_read (u : Fin n → ℝ) (hw : W ⊆ g.ring i) :
    g.seen (i.val+1) u =
      truth g.J ∪ (g.retained i u W).read ∪ (g.active u W).read := by
  simp only [seen,panel,Panel.read,← g.split_support i u hw,image_union,union_assoc]
  rfl

theorem budget_eq (X : ℝ) (u : Fin n → ℝ) (W : Finset Site) :
    g.budget X i u W = cmi (H g.μ X g.W) (truth g.P)
        (truth g.J ∪ (g.retained i u W).read) (truth W) := by
  rw [budget,g.retained_read]

theorem next_tags (u : Fin n → ℝ) :
    (g.seen (i.val+1) u).toRight = (g.seen i.val u).toRight ∪ (g.current i u).read.toRight := by
  rw [g.next]
  ext j
  simp

theorem report_tags (hu : u ∈ cube (Fin n)) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (g.seen (i.val+1) (Function.update u i t)).toRight =
      (g.seen i.val u).toRight ∪ (g.current i (Function.update u i t)).read.toRight := by
  rw [g.next_tags,g.past hu i ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem
end
