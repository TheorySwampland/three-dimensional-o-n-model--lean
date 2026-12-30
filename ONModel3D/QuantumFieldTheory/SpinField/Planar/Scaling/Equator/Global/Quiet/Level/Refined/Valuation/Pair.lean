module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Valuation.Inversion
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith

/-! Consistency of the coefficient assigned to a group of atoms.
The observed pairs are widely separated. Auxiliary tests at a shorter
distance connect any two such pairs by changes of one endpoint.
Only the subsets of allowed windows enter the identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation

open Finset

variable {ι : Type*} [DecidableEq ι] {S U W : Finset ι} {i j k l : ι}
    {f g : Finset ι → ℝ}

variable {test wide : ι → ι → Prop} {ok : Finset ι → Prop} {q : ι → ι → Finset ι → ℝ}

/-- Test pairs and the more distant pairs on which a primitive is required. -/
structure Separation (test wide : ι → ι → Prop) : Prop where
  different : ∀ {i j}, test i j → i ≠ j
  flip : ∀ {i j}, test i j → test j i
  included : ∀ {i j}, wide i j → test i j
  bridge : ∀ {i j k l}, wide i j → wide k l → test i k ∨ test i l

/-- Symmetry and the two orders for adding one atom to the condition. -/
structure Chain (test : ι → ι → Prop) (ok : Finset ι → Prop)
    (q : ι → ι → Finset ι → ℝ) : Prop where
  sub : ∀ {U S}, ok S → U ⊆ S → ok U
  flip : ∀ {S i j}, test i j → ok (insert i (insert j S)) → i ∉ S → j ∉ S →
    q i j S = q j i S
  switch : ∀ {S i j k}, test i j → test i k → j ≠ k →
    ok (insert i (insert j (insert k S))) → i ∉ S → j ∉ S → k ∉ S →
    q i j (insert k S) - q i j S = q i k (insert j S) - q i k S

def coefficient (q : ι → ι → Finset ι → ℝ) (i j : ι) (S : Finset ι) : ℝ :=
  alternating (q i j) ((S.erase i).erase j)

theorem Chain.reversal (h : Chain test ok q) (ht : test i j)
    (hs : ok S) (hi : i ∈ S) (hj : j ∈ S) :
    coefficient q i j S = coefficient q j i S := by
  rw [coefficient,coefficient,erase_right_comm]
  refine alternating_congr fun T hT => ?_
  have hh := hT.trans ((erase_subset ..).trans (erase_subset ..))
  exact h.flip ht (h.sub hs (insert_subset hi (insert_subset hj hh)))
    (notMem_mono hT (notMem_erase _ _))
    (notMem_mono (hT.trans (erase_subset ..)) (notMem_erase _ _))

theorem Chain.common (h : Chain test ok q) (d : Separation test wide)
    (h₁ : test i j) (h₂ : test i k) (hs : ok S) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
    coefficient q i j S = coefficient q i k S := by
  by_cases he : j = k
  · rw [he]
  have hk' := mem_erase_of_ne_of_mem (Ne.symm he) (mem_erase_of_ne_of_mem (d.different h₂).symm hk)
  have hj' := mem_erase_of_ne_of_mem he (mem_erase_of_ne_of_mem (d.different h₁).symm hj)
  let U := ((S.erase i).erase j).erase k
  have hk₀ : k ∉ U := notMem_erase _ _
  have hj₀ : j ∉ U := notMem_mono (erase_subset ..) (notMem_erase _ _)
  have hi₀ : i ∉ U := notMem_mono ((erase_subset ..).trans (erase_subset ..)) (notMem_erase _ _)
  have hU : U ⊆ S := (erase_subset ..).trans ((erase_subset ..).trans (erase_subset ..))
  have ha : (S.erase i).erase j = insert k U := (insert_erase hk').symm
  have hb : (S.erase i).erase k = insert j U := by
    unfold U
    rw [erase_right_comm (a := j) (b := k),insert_erase hj']
  rw [coefficient,coefficient,ha,hb,alternating_insert _ hk₀,alternating_insert _ hj₀]
  refine alternating_congr fun T hT => h.switch h₁ h₂ he ?_
    (notMem_mono hT hi₀) (notMem_mono hT hj₀) (notMem_mono hT hk₀)
  exact h.sub hs (insert_subset hi (insert_subset hj (insert_subset hk (hT.trans hU))))

theorem Chain.independent (h : Chain test ok q) (d : Separation test wide)
    (h₁ : wide i j) (h₂ : wide k l) (hs : ok S)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S) :
    coefficient q i j S = coefficient q k l S := by
  rcases d.bridge h₁ h₂ with e | e
  · exact (h.common d (d.included h₁) e hs hi hj hk).trans
      ((h.reversal e hs hi hk).trans (h.common d (d.flip e) (d.included h₂) hs hk hi hl))
  · exact (h.common d (d.included h₁) e hs hi hj hl).trans
      ((h.reversal e hs hi hl).trans ((h.common d (d.flip e) (d.flip (d.included h₂))
        hs hl hi hk).trans (h.reversal (d.included h₂) hs hk hl).symm))

def interaction (wide : ι → ι → Prop) (q : ι → ι → Finset ι → ℝ) (S : Finset ι) : ℝ := by
  classical
  exact if h : ∃ z : ι × ι, z.1 ∈ S ∧ z.2 ∈ S ∧ wide z.1 z.2
    then -coefficient q h.choose.1 h.choose.2 S else 0

def primitive (wide : ι → ι → Prop) (q : ι → ι → Finset ι → ℝ) : Finset ι → ℝ :=
  sum (interaction wide q)

theorem Chain.small (h : Chain test ok q) (d : Separation test wide)
    (hs : ok S) (hp : wide i j) (hi : i ∈ S) (hj : j ∈ S) :
    interaction wide q S = -coefficient q i j S := by
  have he : ∃ z : ι × ι, z.1 ∈ S ∧ z.2 ∈ S ∧ wide z.1 z.2 := ⟨(i,j),hi,hj,hp⟩
  obtain ⟨hi',hj',hp'⟩ := he.choose_spec
  rw [interaction,dite_eq_left he]
  exact congrArg Neg.neg (h.independent d hp' hp hs hi' hj' hi hj)

theorem Chain.atom (h : Chain test ok q) (d : Separation test wide)
    (hp : wide i j) (hs : ok (insert i (insert j U))) (hi : i ∉ U) (hj : j ∉ U) :
    difference (primitive wide q) i j U = q i j U := by
  have hij := d.different (d.included hp)
  refine difference_eq hij hi hj fun T hT => ?_
  have hv := h.sub hs (insert_subset_insert i (insert_subset_insert j hT))
  rw [h.small d hv hp (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)),coefficient]
  rw [erase_insert (by simp [hij,notMem_mono hT hi]),erase_insert (notMem_mono hT hj)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation
