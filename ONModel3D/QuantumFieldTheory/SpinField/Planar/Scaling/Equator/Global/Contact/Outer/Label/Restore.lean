module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Amplitude

/-! The actual table of joint labels and the two conditional laws suffice
to reconstruct the original distribution within the two one-sided errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label

open Finset Matrix Redraw

variable {X Y I J U V Z : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype Z]
    [DecidableEq U] [DecidableEq V] [DecidableEq I] [DecidableEq J]
    (a : X × U → I) (b : Y × V → J)
    {P : Matrix ((X × U) × (Y × V)) Z ℝ}

def labels (P : Matrix ((X × U) × (Y × V)) Z ℝ) := table (tag a) (tag b) P

def restore (P : Matrix ((X × U) × (Y × V)) Z ℝ) :=
  Channel.reconstructedDensity a b (cond a (left P)) (cond b (right P)) (labels a b P)

theorem restore_eq (x : (X × U) × (Y × V)) (z : Z) :
    restore a b P x z = joint (tag a) (tag b) (left P) (right P) (P.col z) x := by
  rw [restore, Channel.reconstructedDensity, of_apply, cond_tag, cond_tag]
  rfl

theorem supported (hp : ∀ x z, 0 ≤ P x z) (u : U) (v : V) (i : I) (j : J) (z : Z)
    (h : labels a b P ((i,u),(j,v)) z ≠ 0) :
    (∑ x, cond a (left P) u x i) = 1 ∧ (∑ y, cond b (right P) v y j) = 1 := by
  obtain ⟨ha,hb⟩ := active (tag a) (tag b) hp h
  rw [cond_sum, cond_sum, div_self ha, div_self hb]
  exact ⟨rfl,rfl⟩

def leftError (P : Matrix ((X × U) × (Y × V)) Z ℝ) :=
  ∑ z, ∑ x, |P x z - redrawLeft (tag a) (left P) (P.col z) x|

def rightError (P : Matrix ((X × U) × (Y × V)) Z ℝ) :=
  ∑ z, ∑ x, |P x z - redrawRight (tag b) (right P) (P.col z) x|

variable [Fintype I] [Fintype J]

theorem normalized (hp : ∀ x z, 0 ≤ P x z) (ht : ∑ z, ∑ x, P x z = 1) :
    ∑ z, ∑ x, restore a b P x z = 1 := by
  refine Eq.trans (sum_congr rfl fun z _ => ?_) ht
  simp_rw [restore_eq]
  exact total _ _ (left_nonneg hp) (right_nonneg hp) (factor hp z)

omit [Fintype J] in
theorem error_le (hp : ∀ x z, 0 ≤ P x z) :
    (∑ z, ∑ x, |P x z - restore a b P x z|) ≤ leftError a P + rightError b P := by
  rw [leftError, rightError, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  simp_rw [restore_eq]
  exact error _ _ (left_nonneg hp) (right_nonneg hp) (factor hp z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label
end
