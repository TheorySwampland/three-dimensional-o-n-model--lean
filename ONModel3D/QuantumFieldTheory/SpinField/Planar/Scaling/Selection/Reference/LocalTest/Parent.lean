module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Erase.Propagation
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith

/-! Every private interior block has a genuine parent map whose orbits reach the root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} {K : Channel b A}

/-- The unique block reading i, with the origin assigned to unused inputs. -/
def parent (K : Channel b A) (i : Site) :=
  if h : ∃ j : Site, ∃ u : ↥K.cell, b • j + u.val = i then h.choose else 0

theorem parent_mem (hc : Mixing.Interior K) {i : Site} {S : Finset Site}
    (hi : i ∈ K.support S) : parent K i ∈ S := by
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hi
  obtain ⟨u,hu,he⟩ := mem_image.mp h
  have hp : ∃ k : Site, ∃ v : ↥K.cell, b • k + v.val = i := ⟨j,⟨u,hu⟩,he⟩
  obtain ⟨v,hv⟩ := hp.choose_spec
  rw [parent,dite_eq_left hp,(Erase.private_of_cell hc) _ j v ⟨u,hu⟩ (hv.trans he.symm)]
  exact hj

theorem parent_box (hc : Mixing.Interior K) (hb : 2 ≤ b) {i : Site} {n : ℕ}
    (hi : i ∈ box (n+1)) : parent K i ∈ box n := by
  rw [parent,box_mem_iff]
  split
  · rename_i hp
    obtain ⟨v,hv⟩ := hp.choose_spec
    intro k
    have ht := hc v.val v.property k
    have hx := (box_mem_iff i (n+1)).mp hi k
    rw [← hv] at hx
    change -(((n+1 : ℕ) : ℤ)) ≤ b • hp.choose k + v.val k ∧
      b • hp.choose k + v.val k ≤ ((n+1 : ℕ) : ℤ) at hx
    rw [nsmul_eq_mul] at hx
    push_cast at hx
    have hb' : (2:ℤ) ≤ b := by omega
    have hn := Int.natCast_nonneg n
    have hu := mul_le_mul_of_nonneg_right hb' hn
    have hz := Int.natCast_nonneg b
    constructor
    · by_contra! h
      have hm := mul_le_mul_of_nonneg_left (show hp.choose k + 1 ≤ -(n:ℤ) by omega) hz
      linarith only [hm,hx.1,le_abs_self (v.val k),ht,hu,hb',hn]
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left (show (n:ℤ) + 1 ≤ hp.choose k by omega) hz
    linarith only [hm,hx.2,neg_le_abs (v.val k),ht,hu,hb',hn]
  intro k
  simp

theorem root (hc : Mixing.Interior K) (hb : 2 ≤ b) (i : Site) :
    ∀ᶠ n : ℕ in atTop, (parent K)^[n] i = 0 := by
  suffices h : ∀ n : ℕ, ∀ j ∈ box n, (parent K)^[n] j = 0 by
    filter_upwards [StatisticalMechanics.eventually_subset_box {i}] with n hn
    exact h n i (hn (mem_singleton_self i))
  intro n
  induction n with
  | zero =>
    intro j hj
    funext k
    have ht := (box_mem_iff j 0).mp hj k
    change j k = 0
    omega
  | succ n ih =>
    intro j hj
    rw [Function.iterate_succ_apply]
    exact ih _ (parent_box hc hb hj)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} (hk : K.push q = q)

theorem erase_parent (hc : Mixing.Interior K) (i : Site) (f : Meet.Reading.Hilbert q) :
    condition q (parent K i) (Reading.Orbit.step hk (condition q i f)) =
      condition q (parent K i) (Reading.Orbit.step hk f) :=
  deletion hk (fun _ h hx => h (parent_mem hc hx)) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
