module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Collar.Screen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Homogeneous information on the spin layer. Removing a measured
register from either complementary set preserves its entropy. The
two directions of a slit comparison then reduce to ordinary readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Open

open Finset UniqueCFT.Entropy Success
open Equator.Plane (layer)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {n k : ℕ} {A B C Z : Finset Sweep.Site}

def localPart (n k : ℕ) (A : Finset Sweep.Site) :=
  part k (inter_subset_right : A ∩ layer n ⊆ layer n)

theorem localPart_eq (k : ℕ) (ha : A ⊆ layer n) : localPart n k A = part k ha :=
  part_same (inter_eq_left.mpr ha)

def ent (x : Space n k) (A : Finset Sweep.Site) : ℝ :=
  Event.entropy (localPart n k A) x

def info (x : Space n k) (A B : Finset Sweep.Site) : ℝ :=
  Mix.value (localPart n k A) (localPart n k B) x

theorem info_eq (x : Space n k) (ha : A ⊆ layer n) (hb : B ⊆ layer n) (hd : Disjoint A B) :
    info x A B = ent x A + ent x B - ent x (A ∪ B) := by
  rw [info,ent,ent,ent,localPart_eq k ha,localPart_eq k hb,localPart_eq k (union_subset ha hb),
    Mix.value_finite (part_factor k ha) (part_factor k hb) (part_apart hd),part_join ha hb hd]
  simp only [Event.entropy,Event.label]
  ring

theorem positive (x : Space n k) (A B : Finset Sweep.Site) : 0 ≤ info x A B :=
  value_nonneg inter_subset_right inter_subset_right x

theorem monotone (x : Space n k) (hb : B ⊆ C) (hd : Disjoint A C) :
    info x A B ≤ info x A C :=
  value_mono (inter_subset_inter hb (Subset.refl (layer n)))
    (hd.mono inter_subset_left inter_subset_left) x

theorem dual (x : Space n k) (ha : A ⊆ layer n) : ent x (layer n \ A) = ent x A := by
  rw [ent,ent,localPart_eq k sdiff_subset,localPart_eq k ha]
  exact entropy_compl disjoint_sdiff_self_left (sdiff_union_of_subset ha) x

theorem subadd (x : Space n k) (ha : A ⊆ layer n) (hb : B ⊆ layer n) (hd : Disjoint A B) :
    ent x (A ∪ B) ≤ ent x A + ent x B := by
  exact sub_nonneg.mp ((positive x _ _).trans_eq (info_eq x ha hb hd))

theorem remove (x : Space n k) (hz : Z ⊆ layer n) (ha : A ⊆ layer n)
    (hd : Disjoint Z A) (z : Register k Z) :
    ent (port k hz z x) (Z ∪ A) = ent (port k hz z x) A := by
  let v := port k hz z x
  have he : ent v Z ≤ 0 := by
    rw [ent,localPart_eq _ hz]
    exact entropy_port hz z x
  refine le_antisymm ((subadd v hz ha hd).trans (add_le_of_nonpos_left he)) ?_
  have hb : Z ∪ (layer n \ (Z ∪ A)) = layer n \ A := by
    ext i
    simp only [mem_union,mem_sdiff]
    grind [Finset.disjoint_left]
  change ent v A ≤ ent v (Z ∪ A)
  rw [← dual v ha,← hb,← dual v (union_subset hz ha)]
  exact (subadd v hz sdiff_subset
    (disjoint_sdiff_self_right.mono_left subset_union_left)).trans (add_le_of_nonpos_left he)

theorem without (x : Space n k) (hz : Z ⊆ layer n) (ha : A ⊆ layer n) (hb : B ⊆ layer n)
    (hd : Disjoint Z (A ∪ B)) (hab : Disjoint A B) (z : Register k Z) :
    info (port k hz z x) A (Z ∪ B) = info (port k hz z x) A B := by
  obtain ⟨hza,hzb⟩ := disjoint_union_right.mp hd
  rw [info_eq _ ha (union_subset hz hb) (disjoint_union_right.mpr ⟨hza.symm,hab⟩),
    info_eq _ ha hb hab,remove x hz hb hzb,union_left_comm A Z B,
    remove x hz (union_subset ha hb) hd]

theorem chain (x : Space n k) (ha : A ⊆ layer n) (hb : B ⊆ layer n) (hc : C ⊆ layer n)
    (h : Disjoint A (B ∪ C)) (hd : Disjoint B C) :
    info x A (B ∪ C) - info x A B = info x C (A ∪ B) - info x C B := by
  obtain ⟨hab,hac⟩ := disjoint_union_right.mp h
  rw [info_eq x ha (union_subset hb hc) h,info_eq x ha hb hab,
    info_eq x hc (union_subset ha hb) (disjoint_union_right.mpr ⟨hac.symm,hd.symm⟩),
    info_eq x hc hb hd.symm,union_comm C (A ∪ B),union_comm C B,union_assoc A B C]
  ring

theorem first (x : Space n k) (ha : A ⊆ layer n) (hb : B ⊆ layer n) (hc : C ⊆ layer n)
    (h : Disjoint A (B ∪ C)) (hd : Disjoint B C) :
    info x A (B ∪ C) - info x A B ≤ info x C (A ∪ B) := by
  rw [chain x ha hb hc h hd]
  exact sub_le_self _ (positive x _ _)

theorem last (x : Space n k) (ha : A ⊆ layer n) (hb : B ⊆ layer n) (hc : C ⊆ layer n)
    (h : Disjoint A (B ∪ C)) (hd : Disjoint B C) :
    info x A (B ∪ C) - info x A B ≤ info x C (layer n \ (B ∪ C)) := by
  have hcb : Disjoint C (A ∪ B) :=
    disjoint_union_right.mpr ⟨(disjoint_union_right.mp h).2.symm,hd.symm⟩
  have hu : info x C (A ∪ B) ≤ 2*ent x C := by
    rw [info,ent,localPart_eq _ hc,localPart_eq _ (union_subset ha hb)]
    exact Event.value_le (part_factor k _) (part_apart hcb) _
  have hs : C ∪ (layer n \ (B ∪ C)) = layer n \ B := by
    ext i
    simp only [mem_sdiff,mem_union]
    grind [Finset.disjoint_left]
  rw [chain x ha hb hc h hd,info_eq x hc hb hd.symm,
    info_eq x hc sdiff_subset (disjoint_sdiff_self_right.mono_left subset_union_right),
    hs,dual _ hb,dual _ (union_subset hb hc),union_comm C B]
  linarith only [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Open
end
