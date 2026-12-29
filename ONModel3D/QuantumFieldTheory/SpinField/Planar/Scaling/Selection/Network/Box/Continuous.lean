module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Continuous.Cut
import Mathlib.Tactic.Ring

/-! Each cut removes a smallest remaining box. Disjointness of the
enlarged boxes keeps every other reading outside the new boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Finset

local notation "Ω" => SpinConfiguration 2
local notation "free" => Recovery.Block.Compact.Cut.law

/-- The free law on an ambient finite graph is dominated on continuous
product tests by the product of the local free laws. -/
theorem continuous_product :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type*} [DecidableEq ι] (s : Finset ι)
      (o : ι → Site) (r : ι → ℕ) {V : Finset Site},
      (∀ i ∈ s, 1 ≤ r i) →
      (s : Set ι).PairwiseDisjoint (fun i => move (o i) (box (4*r i))) →
      (∀ i ∈ s, move (o i) (box (4*r i)) ⊆ V) →
      ∀ f : ι → Ω → ℝ, (∀ i ∈ s, Continuous (f i)) →
        (∀ i ∈ s, ∀ σ, 0 ≤ f i σ) →
        (∀ i ∈ s, DependsOn (f i) (move (o i) (box (r i)) : Set Site)) →
        (∫ σ, ∏ i ∈ s, f i σ ∂(free V).toMeasure) ≤
          C^s.card * ∏ i ∈ s, ∫ σ, f i σ ∂(free (move (o i) (box (4*r i)))).toMeasure := by
  obtain ⟨C,hC,hcut⟩ := cut_at_center
  refine ⟨C,hC,fun {ι} _ s => ?_⟩
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro o r V hr hd hV f hc hn hf
    rcases s.eq_empty_or_nonempty with hnil|hs
    · subst s
      simp
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image r hs
    let t := s.erase i
    let D := move (o i) (box (4*r i))
    let Q (j : ι) := move (o j) (box (r j))
    let B := t.biUnion Q
    let G (σ : Ω) := ∏ j ∈ t, f j σ
    have hts : t ⊆ s := erase_subset _ _
    have hdi (j : ι) (hj : j ∈ t) :
        Disjoint D (move (o j) (box (4*r j))) :=
      hd hi (hts hj) (mem_erase.mp hj).1.symm
    have hQ (j : ι) : Q j ⊆ move (o j) (box (4*r j)) :=
      move_box_mono _ (by omega)
    have hB : B ⊆ V := by
      intro y hy
      obtain ⟨j,hj,hjy⟩ := mem_biUnion.mp hy
      exact hV j (hts hj) (hQ j hjy)
    have hgap (x : Site) (hx : x ∈ move (o i) (box (2*r i))) (y : Site) (hy : y ∈ B) :
        4*(r i:ℝ) ≤ ‖x-y‖ := by
      obtain ⟨j,hj,hjy⟩ := mem_biUnion.mp hy
      exact gap (hmin j (hts hj)) (hdi j hj) hx hjy
    have hG : Continuous G := continuous_finsetProd _ fun j hj => hc j (hts hj)
    have hGn (σ : Ω) : 0 ≤ G σ := Finset.prod_nonneg fun j hj => hn j (hts hj) σ
    have hGd : DependsOn G (B : Set Site) := by
      intro σ τ h
      exact Finset.prod_congr rfl fun j hj => hf j (hts hj)
        (fun y hy => h y (mem_biUnion.mpr ⟨j,hj,hy⟩))
    have hOnce := hcut (o i) (hr i hi) (hV i hi) hB hgap (f i) G
      (hc i hi) hG (hn i hi) hGn (hf i hi) hGd
    have hsub (j : ι) (hj : j ∈ t) : move (o j) (box (4*r j)) ⊆ V \ D := by
      intro y hy
      exact mem_sdiff.mpr ⟨hV j (hts hj) hy,fun hy' => Finset.disjoint_left.mp (hdi j hj) hy' hy⟩
    have hdt : (t : Set ι).PairwiseDisjoint (fun j => move (o j) (box (4*r j))) :=
      fun _ hj _ hk hjk => hd (hts hj) (hts hk) hjk
    have hPrevious := ih t (erase_ssubset hi) o r (fun j hj => hr j (hts hj)) hdt hsub
      f (fun j hj => hc j (hts hj)) (fun j hj => hn j (hts hj)) (fun j hj => hf j (hts hj))
    have hI : 0 ≤ ∫ σ, f i σ ∂(free D).toMeasure := integral_nonneg (hn i hi)
    have hcard : s.card = t.card+1 := by
      have he : t.card = s.card-1 := card_erase_of_mem hi
      have hsp := card_pos.mpr hs
      omega
    calc
      _ = ∫ σ, f i σ * G σ ∂(free V).toMeasure :=
        integral_congr_ae (.of_forall fun σ => (mul_prod_erase s (fun j => f j σ) hi).symm)
      _ ≤ _ := hOnce
      _ ≤ (C * ∫ σ, f i σ ∂(free D).toMeasure) * (C^t.card *
          ∏ j ∈ t, ∫ σ, f j σ ∂(free (move (o j) (box (4*r j)))).toMeasure) :=
        mul_le_mul_of_nonneg_left hPrevious (mul_nonneg (zero_le_one.trans hC) hI)
      _ = _ := by
        rw [hcard,pow_succ,← mul_prod_erase s (fun j =>
          ∫ σ, f j σ ∂(free (move (o j) (box (4*r j)))).toMeasure) hi]
        ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box
end
