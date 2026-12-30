module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Open.Finite
import Mathlib.Tactic.Linarith

/-! A slit with a middle part and a collection of ends. Before
measurement one side contains the previous conditioning set.
After measurement, the two parts of the slit face opposite sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Open

open Finset UniqueCFT.Entropy Success
open Equator.Plane (layer)

variable {n k : ℕ} {A D R : Finset Sweep.Site}

structure Slice (n : ℕ) (A D R : Finset Sweep.Site) where
  K : Finset Sweep.Site
  L : Finset Sweep.Site
  Y : Finset Sweep.Site
  U : Finset Sweep.Site
  E : Finset Sweep.Site
  M : Finset Sweep.Site
  a : A ⊆ layer n
  d : D ⊆ layer n
  r : R ⊆ layer n
  both : K ∪ L ⊆ layer n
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

namespace Slice

variable (s : Slice n A D R)

theorem y : s.Y ⊆ layer n := s.record.trans s.both

theorem ur : s.U ⊆ R := by
  exact (show s.U ⊆ s.U ∪ s.E ∪ s.M from subset_union_left.trans subset_union_left).trans
    s.new.le

theorem er : s.E ⊆ R :=
  (show s.E ⊆ s.U ∪ s.E ∪ s.M from subset_union_right.trans subset_union_left).trans s.new.le

theorem mr : s.M ⊆ R :=
  (show s.M ⊆ s.U ∪ s.E ∪ s.M from subset_union_right).trans s.new.le

theorem front : A ∪ s.K ⊆ layer n := union_subset s.a (s.left.trans s.d)

theorem back : s.L ⊆ layer n := subset_union_right.trans s.both

theorem inside : A ∪ s.U ⊆ layer n := union_subset s.a (s.ur.trans s.r)

theorem open_cost (x : Space n k) :
    info x A (s.K ∪ s.L) - info x A s.K ≤ info x (A ∪ s.K) s.L := by
  have hk := s.left.trans s.d
  have hd := disjoint_union_left.mpr ⟨(disjoint_union_right.mp s.disjoint).2,s.split⟩
  refine (first x s.a hk s.back s.disjoint s.split).trans_eq ?_
  rw [info,info,localPart_eq k s.back,localPart_eq k s.front,value_swap hd.symm]

theorem post (x : Space n k) (z : Register k s.Y) :
    info (port k s.y z x) A R - info (port k s.y z x) A s.U ≤
      info (port k s.y z x) s.E (A ∪ s.U) +
      info (port k s.y z x) s.M (layer n \ (s.Y ∪ R)) := by
  let v := port k s.y z x
  have hd : Disjoint A (s.U ∪ s.E ∪ s.M) := s.apr.mono_right s.new.le
  have hu := s.ur.trans s.r
  have he := s.er.trans s.r
  have hm := s.mr.trans s.r
  have h₀ := first v s.a hu he (disjoint_union_right.mp hd).1 s.ends
  have h₁ := last v s.a (union_subset hu he) hm hd s.middle
  rw [s.new] at h₁
  have hr : layer n \ R = s.Y ∪ (layer n \ (s.Y ∪ R)) := by
    have hy := s.y
    have ha := s.away
    ext i
    simp only [mem_union,mem_sdiff]
    grind [Finset.disjoint_left]
  have ha : Disjoint s.Y (s.M ∪ (layer n \ (s.Y ∪ R))) :=
    disjoint_union_right.mpr ⟨s.away.mono_right s.mr,
      disjoint_sdiff_self_right.mono_left subset_union_left⟩
  have hb : Disjoint s.M (layer n \ (s.Y ∪ R)) :=
    disjoint_sdiff_self_right.mono_left (s.mr.trans subset_union_right)
  rw [hr,show v = port k s.y z x from rfl,without x s.y hm sdiff_subset ha hb] at h₁
  unfold v at h₀
  linarith only [h₀,h₁]

theorem measured (x : Space n k) :
    ∑ z, Mix.gain (part k s.a) (part k (s.ur.trans s.r)) (part k s.r) (port k s.y z x) ≤
      reading s.y (s.er.trans s.r) s.inside x +
      reading s.y (s.mr.trans s.r) (sdiff_subset : layer n \ (s.Y ∪ R) ⊆ layer n) x := by
  rw [reading,reading,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have h := s.post x z
  simp only [info,localPart_eq k s.a,localPart_eq k s.r,localPart_eq k (s.ur.trans s.r),
    localPart_eq k (s.er.trans s.r),localPart_eq k (s.mr.trans s.r),localPart_eq k s.inside,
    localPart_eq k sdiff_subset] at h
  exact h

end Slice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Open
end
