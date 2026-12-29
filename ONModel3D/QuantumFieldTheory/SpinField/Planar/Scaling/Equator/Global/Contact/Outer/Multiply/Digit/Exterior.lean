module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Digit
import Mathlib.Tactic.Tauto

/-! Cutting off the low digits leaves the two high registers and
the entire complement of the refined patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Digit

open MeasureTheory UniqueCFT.Entropy
open Plane (block Bit)
open Plane.Bridge (Config)
open Entry (head Head observe)
open Recovery.Block.Variation (cell)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

variable {A P : Finset Sweep.Site} {k m : ℕ} {D : Finset Bit}

theorem extra_disjoint (A P : Finset Sweep.Site) (k m : ℕ) :
    Disjoint (high A k m) (outer A P k m) :=
  (show Disjoint (block m A) (block m P \ block m A) from disjoint_sdiff_self_right).mono
    Finset.sdiff_subset Finset.sdiff_subset

theorem extra_union (ha : A ⊆ P) (k m : ℕ) :
    high A k m ∪ outer A P k m = high P k m := by
  ext i
  have h : i.1 ∈ A → i.1 ∈ P := fun hi => ha hi
  simp only [high,outer,Finset.mem_union,Finset.mem_sdiff,Plane.mem_block]
  tauto

theorem high_union (h : k ≤ m) (hp : block m P ⊆ D) :
    high P k m ∪ (D \ block m P) = D \ block k P := by
  ext i
  have h₁ : i ∈ block m P → i ∈ D := fun hi => hp hi
  have h₂ : i ∈ block k P → i ∈ block m P :=
    fun hi => Plane.block_mono h (Finset.Subset.refl P) hi
  simp only [high,Finset.mem_union,Finset.mem_sdiff]
  tauto

def exterior (ha : A ⊆ P) (h : k ≤ m) (hp : block m P ⊆ D) :
    Pattern (D \ block k P) ≃ extra A P k m × Pattern (D \ block m P) :=
  let e := split (extra_disjoint A P k m) (extra_union ha k m)
  let hd : Disjoint (high P k m) (D \ block m P) :=
    (show Disjoint (block m P) (D \ block m P) from disjoint_sdiff_self_right).mono_left
      Finset.sdiff_subset
  (split hd (high_union h hp)).trans (e.prodCongr (Equiv.refl _))

theorem left_low {I : Type} [DecidableEq I] (μ : Measure Config) (ha : A ⊆ P)
    (h : k ≤ m) (hp : block m P ⊆ D) (a : Head A P k → I) :
    Entry.left μ (head A P k) (observe (D \ block k P)) (Label.tag a) =
      Entry.left μ (head A P k) (fun σ => (tail A P k m σ,observe (D \ block m P) σ))
        (Label.tag a) :=
  (Clamp.left_reindex μ _ _ (exterior ha h hp) (fun _ => rfl)).symm

def law (ν : ProbabilityMeasure Config) (A P : Finset Sweep.Site) (k m : ℕ) (D : Finset Bit)
    (w : (Head A P k × extra A P k m) × Pattern (D \ block m P)) : ℝ :=
  ν.toMeasure.real (cell (fun σ => (head A P k σ,tail A P k m σ)) w.1 ∩
    cell (observe (D \ block m P)) w.2)

theorem measurable_tail (A P : Finset Sweep.Site) (k m : ℕ) : Measurable (tail A P k m) :=
  (Entry.measurable_observe _).prodMk (Entry.measurable_observe _)

theorem sum_law (ν : ProbabilityMeasure Config) (A P : Finset Sweep.Site) (k m : ℕ) (D : Finset Bit) :
    ∑ w, law ν A P k m D w = 1 := by
  rw [Fintype.sum_prod_type]
  exact Clamp.total_joint ν ((Entry.measurable_head A P k).prodMk (measurable_tail A P k m))
    (Entry.measurable_observe _)

theorem law_low (ν : ProbabilityMeasure Config) (A P : Finset Sweep.Site) (k m : ℕ)
    (D : Finset Bit) (x : Head A P k) (z : extra A P k m × Pattern (D \ block m P)) :
    ν.toMeasure.real (cell (head A P k) x ∩
      cell (fun σ => (tail A P k m σ,observe (D \ block m P) σ)) z) =
      law ν A P k m D ((x,z.1),z.2) := by
  unfold law
  congr 1
  ext σ
  simp only [cell,Set.mem_ofPred_eq,Set.mem_inter_iff,Prod.ext_iff,and_assoc]

end Digit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
