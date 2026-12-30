module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Width.Restrict

/-! Sample the two sides of a slit, its record and its unread
pieces on the same sites. A set-theoretic partition suffices,
regardless of which part contains the boundary sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Width

open Filter Set
open Equator.Plane (layer)
open Lift (picks Carries)
open Strong (zone_layer zone_disjoint zone_union mem_zone)

structure Layout (A D R B : Set ℂ) where
  K : Set ℂ
  L : Set ℂ
  Y : Set ℂ
  U : Set ℂ
  E : Set ℂ
  M : Set ℂ
  disjoint : Disjoint A (K ∪ L)
  apr : Disjoint A R
  left : K ⊆ D
  split : Disjoint K L
  old : U ⊆ K ∪ L
  record : Y ⊆ K ∪ L
  away : Disjoint Y R
  ends : Disjoint U E
  middle : Disjoint (U ∪ E) M
  new : U ∪ E ∪ M = R
  prior : Y ⊆ B

variable {s : ℝ} {n k l : ℕ} {A D R B X Y : Set ℂ}

theorem picks_subset (h : X ⊆ Y) : picks s n X ⊆ picks s n Y := by
  intro _ hi
  exact mem_zone.mpr ⟨(mem_zone.mp hi).1,h (mem_zone.mp hi).2⟩

theorem picks_union (s : ℝ) (n : ℕ) (X Y : Set ℂ) :
    picks s n (X ∪ Y) = picks s n X ∪ picks s n Y :=
  zone_union ..

theorem picks_compl (s : ℝ) (n : ℕ) (X : Set ℂ) :
    picks s n Xᶜ = layer n \ picks s n X := by
  ext i
  simp only [picks,mem_zone,mem_compl_iff,Finset.mem_sdiff]
  tauto

theorem picks_empty (s : ℝ) (n : ℕ) : picks s n ∅ = ∅ := by
  ext i
  simp [picks,mem_zone]

namespace Layout

variable (f : Layout A D R B)

def sample (s : ℝ) (n : ℕ) : Open.Slice n (picks s n A) (picks s n D) (picks s n R) where
  K := picks s n f.K
  L := picks s n f.L
  Y := picks s n f.Y
  U := picks s n f.U
  E := picks s n f.E
  M := picks s n f.M
  a := zone_layer ..
  d := zone_layer ..
  r := zone_layer ..
  both := by rw [← picks_union]; exact zone_layer ..
  disjoint := by rw [← picks_union]; exact zone_disjoint _ _ _ f.disjoint
  apr := zone_disjoint _ _ _ f.apr
  left := picks_subset f.left
  split := zone_disjoint _ _ _ f.split
  old := by rw [← picks_union]; exact picks_subset f.old
  record := by rw [← picks_union]; exact picks_subset f.record
  away := zone_disjoint _ _ _ f.away
  ends := zone_disjoint _ _ _ f.ends
  middle := by rw [← picks_union]; exact zone_disjoint _ _ _ f.middle
  new := by rw [← picks_union,← picks_union,f.new]

theorem carries (g : Strip k l (A ∪ f.K) f.L B) (e : Strip k l f.E (A ∪ f.U) B)
    (m : Strip k l f.M (f.Y ∪ R)ᶜ B) : Carries (512*k) l A D R B := by
  have hu : f.U ⊆ R := (subset_union_left.trans subset_union_left).trans f.new.le
  have he : f.E ⊆ R := (subset_union_right.trans subset_union_left).trans f.new.le
  have hm : f.M ⊆ R := subset_union_right.trans f.new.le
  have hd := f.away.symm
  have ha := f.disjoint.mono_right f.record
  have hg := Width.restrict g (empty_subset B) disjoint_bot_right disjoint_bot_right
  have hf := Width.restrict e f.prior (hd.mono_left he)
    (disjoint_union_left.mpr ⟨ha,hd.mono_left hu⟩)
  have hh := Width.restrict m f.prior (hd.mono_left hm)
    (disjoint_compl_left.mono_right subset_union_left)
  filter_upwards [hg,hf,hh] with s h₁ h₂ h₃
  filter_upwards [h₁,h₂,h₃] with n hg hf hh
  rw [picks_empty,picks_union] at hg
  rw [picks_union] at hf
  rw [picks_compl,picks_union] at hh
  exact ⟨⟨f.sample s n,hg,hf,hh⟩⟩

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Width
end
