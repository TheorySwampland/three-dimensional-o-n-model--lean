module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Reading.Crop

/-! Insert one signed coordinate at a time and pay only for the three coordinate steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice

open Finset Reference
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside)
open StatisticalMechanics (move mem_move)
open Word.Survey (Sheet innerSheet)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Reference.Expansion ℕ A X} {s k m n j N : ℕ} {e : Site} {x : X}
    {S V : Finset Site}

def sectionOf (v : Site) (I : Finset (Fin 3)) : Site := fun i => if i ∈ I then v i else 0

theorem section_le (v : Site) (I : Finset (Fin 3)) : ‖sectionOf v I‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  unfold sectionOf
  split
  · exact norm_le_pi_norm v i
  simp

theorem split_axis (v : Site) {I : Finset (Fin 3)} {i : Fin 3} (hi : i ∉ I) :
    ∃ (e : Site) (a : ℕ), ‖e‖ ≤ 1 ∧ (a:ℝ) ≤ ‖v‖ ∧
      sectionOf v (insert i I) = a • e + sectionOf v I := by
  let e : Site := fun j => if i = j then if 0 ≤ v i then 1 else -1 else 0
  refine ⟨e,(v i).natAbs,?_,?_,?_⟩
  · rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    unfold e
    split_ifs <;> simp
  · simpa only [Int.norm_eq_abs,Nat.cast_natAbs,Int.cast_abs] using norm_le_pi_norm v i
  funext j
  by_cases hj : i = j
  · subst j
    by_cases hv : 0 ≤ v i
    · simp [sectionOf,e,hi,hv,nsmul_eq_mul,abs_of_nonneg hv]
    · simp [sectionOf,e,hi,hv,nsmul_eq_mul,abs_of_neg (lt_of_not_ge hv)]
  simp [sectionOf,e,hj,Ne.symm hj]

theorem section_price (hc : Compatible U) {δ r : ℝ} (hN : r ≤ (N:ℝ)) (f : (↥(box n) → A) → ℝ)
    (hf : ∀ y, |f y| ≤ 1)
    (ha : ∀ g : (↥(box (N+n)) → A) → ℝ, (∀ y, |g y| ≤ 1) → ∀ e : Site, ‖e‖ ≤ 1 →
      ∀ j : ℕ, (j:ℝ) ≤ r → |w U s k x (j • e) g| ≤ δ)
    (v : Site) (hv : ‖v‖ ≤ r) (I : Finset (Fin 3)) :
    |w U s k x (sectionOf v I) f| ≤ I.card * δ := by
  induction I using Finset.induction_on with
  | empty =>
    rw [show sectionOf v ∅ = 0 by funext j; simp [sectionOf]]
    simp [w]
  | @insert i I hi ih =>
    obtain ⟨e,a,he,hv',heq⟩ := split_axis v hi
    have hmem : sectionOf v I ∈ box N :=
      Critical.mem_box_norm.mpr ((section_le v I).trans (hv.trans hN))
    have hh := move_inside hmem (le_refl (N+n))
    have ht := ha (f ∘ crop hh) (fun _ => hf _) e he a (hv'.trans hv)
    rw [hc.sub,← heq] at ht
    rw [w] at ih ⊢
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ δ]
    exact (abs_sub_le _ _ _).trans (add_le_add ht ih)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice
end
