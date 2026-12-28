module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Fiber
import Mathlib.Analysis.InnerProductSpace.Subspace

/-! In the physical reflection space every bounded energy interval
contains only finitely many levels. This supplies a strictly larger
exponent than the energy of a fixed charge, uniformly over all
excited components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Selection.Threshold
open scoped InnerProductSpace

variable {P : Fiber} {χ : P.Charge} {α : ℝ}

def energies (P : Fiber) (L : ℝ) : Set ℝ :=
  {e | e ≤ L ∧ ∃ x : P.E, x ∈ level P.heat e ∧ x ≠ 0}

theorem distinct {e f : ℝ} {x y : P.E} (he : x ∈ level P.heat e)
    (hf : y ∈ level P.heat f) (h : e ≠ f) : ⟪x,y⟫_ℝ = 0 := by
  have hn : Real.exp (-f) ≠ Real.exp (-e) :=
    fun hz => h (neg_injective (Real.exp_injective hz)).symm
  exact P.symmetric.orthogonalFamily_eigenspaces.pairwise hn hf x he

theorem finite_energies (P : Fiber) (L : ℝ) : (energies P L).Finite := by
  choose x hx using fun e : energies P L => e.property.2
  let v (e : energies P L) : band P.heat L :=
    ⟨x e,level_le_band e.property.1 (hx e).1⟩
  have hi : LinearIndependent ℝ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · exact fun e h => (hx e).2 (congrArg Subtype.val h)
    · exact fun e f hef => distinct (hx e).1 (hx f).1 (fun h => hef (Subtype.ext h))
  exact hi.finite

/-- A threshold strictly above the ground, with no intervening levels. -/
structure Gap (P : Fiber) (χ : P.Charge) (α : ℝ) : Prop where
  strict : P.bottom χ < α
  width : α ≤ P.bottom χ + 1
  lower : ∀ {e : ℝ} {v : P.E}, P.bottom χ < e → v ∈ level P.heat e → v ≠ 0 → α ≤ e

theorem exists_gap (P : Fiber) (χ : P.Charge) : ∃ α, Gap P χ α := by
  classical
  let d := P.bottom χ
  let S := insert (d+1) (energies P (d+1) ∩ Set.Ioi d)
  have hS : S.Finite := ((finite_energies P (d+1)).subset Set.inter_subset_left).insert _
  have hd : d+1 ∈ S := Set.mem_insert _ _
  have hne : hS.toFinset.Nonempty := ⟨d+1,hS.mem_toFinset.mpr hd⟩
  let a := hS.toFinset.min' hne
  have ha : a ∈ S := hS.mem_toFinset.mp (Finset.min'_mem _ _)
  have hl (e : ℝ) (he : e ∈ S) : a ≤ e := Finset.min'_le _ _ (hS.mem_toFinset.mpr he)
  refine ⟨a,?_,hl _ hd,?_⟩
  · rcases Set.mem_insert_iff.mp ha with he | he
    · exact he.symm ▸ lt_add_one d
    · exact he.2
  · intro e v h hv hn
    rcases le_total (d+1) e with he | he
    · exact (hl _ hd).trans he
    · exact hl _ (Set.mem_insert_of_mem _ ⟨⟨he,v,hv,hn⟩,h⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
