module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Region.Info
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Record.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage
public import UniqueCFT.Entropy.Partition.Law
import Mathlib.Tactic.Linarith

/-! After reading the record, split a slit into its middle and its
ends. Pay an ordinary information at each part, using purity to read
the opposite side at the ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open UniqueCFT.Entropy UniqueCFT.Entropy.Partition

section
variable {α : Type*} [DecidableEq α] {U Z A X W₀ W₁ B C : Finset α}

structure Slit (U Z A X W₀ W₁ : Finset α) : Prop where
  z : Z ⊆ U
  a : A ⊆ U \ Z
  q : X ∪ W₁ ∪ W₀ ⊆ U \ Z
  aq : Disjoint A (X ∪ W₁ ∪ W₀)
  middle : Disjoint X W₁
  ends : Disjoint (X ∪ W₁) W₀

namespace Slit

variable {S : Finset α → ℝ} {T : Finset α → Finset α → ℝ}

private theorem first (hs : Submodular S) (hd : Disjoint B C) :
    cmi S A B C ≤ cmi S C ∅ (B ∪ A) := by
  rw [cmi_symm S A B C]
  have he : C ∩ B ⊆ ∅ := by
    intro i hi
    obtain ⟨hc,hb⟩ := Finset.mem_inter.mp hi
    exact (Finset.disjoint_left.mp hd hb hc).elim
  simpa only [Finset.empty_union] using hs.cmi_le_chain (D := A) he

private theorem last (hs : Submodular S) (hp : PureOn S U)
    (ha : A ⊆ U) (hbc : B ∪ C ⊆ U) (hd : Disjoint A (B ∪ C)) (hb : Disjoint B C) :
    cmi S A B C ≤ cmi S C ∅ (U \ (B ∪ C)) := by
  let D := U \ (A ∪ B ∪ C)
  have hu : A ∪ B ∪ C ⊆ U := by
    rw [Finset.union_assoc]
    exact Finset.union_subset ha hbc
  have hD : Disjoint (A ∪ B ∪ C) D := disjoint_sdiff_self_right
  obtain ⟨⟨had,hbd⟩,hcd⟩ :=
    (show (Disjoint A D ∧ Disjoint B D) ∧ Disjoint C D from by
      simpa only [Finset.disjoint_union_left] using hD)
  obtain ⟨hab,hac⟩ := Finset.disjoint_union_right.mp hd
  rw [hp.cmi_dual hab hac had hb hbd hcd (Finset.union_sdiff_of_subset hu)]
  refine (first hs hcd.symm).trans ?_
  have hE : D ∪ A = U \ (B ∪ C) := by
    have hsub := Finset.subset_sdiff.mpr ⟨ha,hd⟩
    ext i
    simp only [D,Finset.mem_sdiff,Finset.mem_union]
    constructor
    · rintro (⟨hi,hn⟩|hi)
      · exact ⟨hi,fun h => hn (h.imp Or.inr id)⟩
      simpa only [Finset.mem_union] using Finset.mem_sdiff.mp (hsub hi)
    rintro ⟨hi,hn⟩
    by_cases h : i ∈ A
    · exact Or.inr h
    exact Or.inl ⟨hi,fun hh => hn (hh.imp (fun h' => h'.resolve_left h) id)⟩
  rw [hE]

private theorem increase (S : Finset α → ℝ) (A B C : Finset α) :
    cmi S A ∅ (B ∪ C) - cmi S A ∅ B = cmi S A B C := by
  rw [cmi_chain,Finset.empty_union,add_sub_cancel_left]

theorem bound (h : Slit U Z A X W₀ W₁) (hl : Law U T) :
    Partition.info T Z A (X ∪ W₁ ∪ W₀) - Partition.info T Z A X ≤
      Partition.info T Z W₀ ((U \ Z) \ (X ∪ W₁ ∪ W₀)) + Partition.info T Z W₁ (X ∪ A) := by
  have hs := hl.submodular Z h.z
  have h₀ := last hs (hl.pure Z h.z) h.a h.q h.aq h.ends
  have h₁ := first (A := A) hs h.middle
  unfold Partition.info
  linarith only [h₀,h₁,increase (T Z) A (X ∪ W₁) W₀,increase (T Z) A X W₁]

theorem x (h : Slit U Z A X W₀ W₁) : X ⊆ U \ Z :=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans h.q)

theorem ax (h : Slit U Z A X W₀ W₁) : Disjoint A (X ∪ Z) :=
  Finset.disjoint_union_right.mpr
    ⟨h.aq.mono_right (Finset.subset_union_left.trans Finset.subset_union_left),
      (Finset.subset_sdiff.mp h.a).2⟩

open Equator.Loop.Time.Light MeasureTheory
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification

theorem output_le (μ : ProbabilityMeasure (α → Bool)) (h : Slit U Z A X W₀ W₁)
    {d : ℕ} [NeZero d]
    {u : unitary (Space (Fin d) (LatticeSpace U) →L[ℂ] Space (Fin d) (LatticeSpace U))}
    (hu : u.val ∈ ampli (Fin d) (Region (h.a.trans Finset.sdiff_subset))) :
    output u (Wave.full μ U) (Region (h.q.trans Finset.sdiff_subset)) -
      output u (Wave.full μ U)
        (Region (Finset.union_subset (h.x.trans Finset.sdiff_subset) h.z)) ≤
        Partition.info (Pinned.profile μ U) Z W₀ ((U \ Z) \ (X ∪ W₁ ∪ W₀)) +
        Partition.info (Pinned.profile μ U) Z W₁ (X ∪ A) := by
  have hxq : X ⊆ X ∪ W₁ ∪ W₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have hyq : Disjoint Z (X ∪ W₁ ∪ W₀) := (Finset.subset_sdiff.mp h.q).2.symm
  have hm (z : UniqueCFT.Entropy.Pattern Z) : recordProjection h.z z ∈
      (Region (h.q.trans Finset.sdiff_subset)).commutant :=
    Region.apart hyq (recordProjection.mem h.z z)
  have hy (z : UniqueCFT.Entropy.Pattern Z) : recordProjection h.z z ∈
      Region (Finset.union_subset (h.x.trans Finset.sdiff_subset) h.z) :=
    Region.mono Finset.subset_union_right (recordProjection.mem h.z z)
  refine (output_record (P := Region (h.x.trans Finset.sdiff_subset)) hu (Region.factor _)
    (Region.mono hxq) (Region.mono Finset.subset_union_left)
    (Region.apart h.aq.symm) (Region.apart h.ax.symm) hy hm
    (recordProjection.total h.z) (Wave.norm_full μ U)).trans ?_
  rw [Region.projected_gain μ h.z h.a h.x h.q h.aq hxq]
  exact h.bound (Pinned.law μ U)

end Slit

def regionWithin (U s : Finset α) : VonNeumannAlgebra (LatticeSpace U) :=
  Region (Finset.inter_subset_right : s ∩ U ⊆ U)

theorem regionWithin_eq {s : Finset α} (h : s ⊆ U) : regionWithin U s = Region h := by
  have he : ∀ r : Finset α, r = s → ∀ hr : r ⊆ U, Region hr = Region h := by
    rintro _ rfl _
    rfl
  exact he _ (Finset.inter_eq_left.mpr h) Finset.inter_subset_right

end

open Equator.Loop.Time.Light MeasureTheory
open Equator.Plane (Bit block block_mono block_sdiff block_union block_disjoint stage stage_info)
open UniqueCFT.Entropy.PulseWord.Algebra.Amplification

variable {U Z A X W₀ W₁ : Finset Sweep.Site}

theorem Slit.digits (h : Slit U Z A X W₀ W₁) (k : ℕ) :
    Slit (block k U) (block k Z) (block k A) (block k X) (block k W₀) (block k W₁) where
  z := block_mono le_rfl h.z
  a := by rw [← block_sdiff]; exact block_mono le_rfl h.a
  q := by rw [← block_sdiff,← block_union,← block_union]; exact block_mono le_rfl h.q
  aq := by rw [← block_union,← block_union]; exact block_disjoint k h.aq
  middle := block_disjoint k h.middle
  ends := by rw [← block_union]; exact block_disjoint k h.ends

theorem Slit.stage_output (μ : ProbabilityMeasure (Bit → Bool)) (h : Slit U Z A X W₀ W₁)
    (k : ℕ) {d : ℕ} [NeZero d]
    {u : unitary (Space (Fin d) (LatticeSpace (block k U)) →L[ℂ]
      Space (Fin d) (LatticeSpace (block k U)))}
    (hu : u.val ∈ ampli (Fin d) (regionWithin (block k U) (block k A))) :
    output u (Wave.full μ (block k U)) (regionWithin (block k U) (block k (X ∪ W₁ ∪ W₀))) -
      output u (Wave.full μ (block k U)) (regionWithin (block k U) (block k (X ∪ Z))) ≤
        Partition.info (stage μ U k) Z W₀ ((U \ Z) \ (X ∪ W₁ ∪ W₀)) +
        Partition.info (stage μ U k) Z W₁ (X ∪ A) := by
  have hb := h.digits k
  rw [regionWithin_eq (hb.a.trans Finset.sdiff_subset)] at hu
  simp only [stage_info,block_sdiff,block_union]
  rw [regionWithin_eq (hb.q.trans Finset.sdiff_subset),
    regionWithin_eq (Finset.union_subset (hb.x.trans Finset.sdiff_subset) hb.z)]
  exact hb.output_le μ hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
