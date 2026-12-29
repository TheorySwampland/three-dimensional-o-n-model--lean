module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Scale

/-! A neutral conjugation leaves all fees intact. Two tables can be
placed on independent parameter coordinates whenever the cross gaps
are bounded and no physical points coincide. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer

open scoped Topology
open scoped Pointwise
variable {α : ℝ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace Track

def reverse (A : Track α X) (b : Bool) : Track α X :=
  { A with q := if b then fun i => !(A.q i) else A.q }

@[simp] theorem reverse_fee (A : Track α X) (b : Bool) (x : X) :
    (A.reverse b).fee x = A.fee x := rfl

def Apart (A : Track α X) (B : Track α Y) : Prop :=
  ∃ C : ℝ, ∀ x y i j, A.z x i ≠ B.z y j ∧ gap α (A.z x i) (B.z y j) ≤ C

theorem apart_of_sets (A : Track α X) (B : Track α Y) {S T : Set (Point 2)}
    (hS : IsCompact S) (hT : IsCompact T) (ha : ∀ x i, A.z x i ∈ S)
    (hb : ∀ y j, B.z y j ∈ T) (hd : Disjoint S T) : A.Apart B := by
  have hc : IsCompact (S - T) := by
    change IsCompact (Set.image2 (· - ·) S T)
    rw [← Set.image_prod]
    exact (hS.prod hT).image (continuous_fst.sub continuous_snd)
  have hm : ContinuousOn (fun p : Point 2 => 1 + radius p ^ (-α)) (S - T) := by
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_sub.mp hp
    have hxy : x ≠ y := fun he => Set.disjoint_left.mp hd hx (he.symm ▸ hy)
    have hu := radius_pos (sub_ne_zero.mpr hxy)
    exact (continuousAt_const.add (continuous_radius.continuousAt.rpow_const
      (Or.inl hu.ne'))).continuousWithinAt
  obtain ⟨C,hC⟩ := hc.bddAbove_image hm
  refine ⟨C,?_⟩
  intro x y i j
  exact ⟨fun he => Set.disjoint_left.mp hd (ha x i) (he.symm ▸ hb y j),
    hC (Set.mem_image_of_mem _ (Set.sub_mem_sub (ha x i) (hb y j)))⟩

theorem Apart.distinct {A : Track α X} {B : Track α Y} (h : A.Apart B) (x y i j) :
    A.z x i ≠ B.z y j := by
  obtain ⟨_,hc⟩ := h
  exact (hc x y i j).1

def join (A : Track α X) (B : Track α Y) (h : A.Apart B) (b : Bool) :
    Track α (X × Y) where
  n := A.n+B.n
  q := Fin.append A.q (B.reverse b).q
  z p := Fin.append (A.z p.1) (B.z p.2)
  continuous := by
    refine continuous_pi fun i => ?_
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact ((continuous_apply i).comp A.continuous).comp continuous_fst
    | right i =>
      simp only [Fin.append_right]
      exact ((continuous_apply i).comp B.continuous).comp continuous_snd
  good p := by
    obtain ⟨ha,hna,hla⟩ := A.good p.1
    obtain ⟨hb,hnb,hlb⟩ := B.good p.2
    refine ⟨Fin.append_injective_iff.mpr ⟨ha,hb,h.distinct p.1 p.2⟩,?_,?_⟩
    · intro i
      cases i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact hna i
      | right i => rw [Fin.append_right]; exact hnb i
    · intro i
      cases i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact hla i
      | right i => rw [Fin.append_right]; exact hlb i
  range := by
    obtain ⟨S,hS,hs,ha⟩ := A.range
    obtain ⟨T,hT,ht,hb⟩ := B.range
    refine ⟨_,hS.union hT,fun x hx => hx.elim (hs x) (ht x),?_⟩
    intro p i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact Or.inl (ha p.1 i)
    | right i => rw [Fin.append_right]; exact Or.inr (hb p.2 i)
  d p := Fin.append (A.d p.1) (B.d p.2)
  paid := by
    obtain ⟨M,hM,ha⟩ := A.paid
    obtain ⟨L,_,hb⟩ := B.paid
    obtain ⟨C,hc⟩ := h
    exact ⟨_,hM.trans (le_max_left M (max L C)),fun p =>
      (ha p.1).append (hb p.2) (fun i j => (hc p.1 p.2 i j).2)⟩

@[simp] theorem join_fee (A : Track α X) (B : Track α Y) (h : A.Apart B)
    (b : Bool) (x : X) (y : Y) :
    (A.join B h b).fee (x,y) = A.fee x * B.fee y := by
  change (∏ i, Fin.append (A.d x) (B.d y) i)⁻¹ = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,mul_inv,fee]

end Track

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
