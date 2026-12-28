module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.White.Definition

/-! The actual microscopic precision of a fine cell is inherited
from its parent height cell. Grouping those children back together
gives exactly the two panels used in the shell test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Letter.Window (Near)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

abbrev Heights (q : ℕ) := Index q → unitInterval

def group (c : Site) (L : ℕ) (v : Site) (q r : ℕ) (b : Bool) : Finset (Fine q r) :=
  Finset.univ.filter fun j => tag c L v q (parent j) = b

def amplitude (ν : ProbabilityMeasure Ω) (L : ℕ) (m : ℝ) {q : ℕ} (e : Near → Heights q)
    {r : ℕ} (j : Fine q r) :=
  Real.sqrt (m * (1 + (e j.1 j.2.1 : ℝ)) / boxSum ν (width L))

variable {c v x : Site} {L q r : ℕ} {ν : ProbabilityMeasure Ω} {m d : ℝ}

theorem mem_group {b : Bool} {j : Fine q r} :
    j ∈ group c L v q r b ↔ tag c L v q (parent j) = b := by
  simp [group]

theorem grouped (hr : 0 < r) (c : Site) (L : ℕ) (v : Site) (q : ℕ) (b : Bool) :
    Height.targets (rooms c L v q) (tag c L v q) b =
      (group c L v q r b).biUnion (cells c L v q r) := by
  ext x
  rw [Height.targets,Finset.mem_biUnion,Finset.mem_biUnion]
  constructor
  · rintro ⟨i,hi,hx⟩
    obtain ⟨j,hj,hh⟩ := child hr hx
    exact ⟨j,mem_group.mpr (by rw [hj]; exact (Finset.mem_filter.mp hi).2),hh⟩
  rintro ⟨j,hj,hx⟩
  exact ⟨parent j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_group.mp hj⟩,
    subset_room (j := j) hx⟩

theorem weight (m : ℝ) (e : Near → Heights q) (b : Bool) {j : Fine q r}
    (hx : x ∈ cells c L v q r j) :
    (Height.panel (rooms c L v q) (tag c L v q) m e b).weight x =
      m * (1 + (e j.1 j.2.1 : ℝ)) := by
  have hp := subset_room hx
  unfold Height.panel
  dsimp only
  rw [Finset.sum_eq_single (parent j)]
  · exact ite_eq_left hp
  · intro k _ h
    exact ite_eq_right fun hk => Finset.disjoint_left.mp (rooms_disjoint c L v q h) hk hp
  simp

theorem amplitude_sq (hX : 0 < boxSum ν (width L)) (hm : 0 < m)
    (e : Near → Heights q) (j : Fine q r) :
    amplitude ν L m e j ^ 2 = m * (1 + (e j.1 j.2.1 : ℝ)) / boxSum ν (width L) := by
  have hh := (e j.1 j.2.1).property.1
  exact Real.sq_sqrt (by positivity)

theorem white (hX : 0 < boxSum ν (width L)) (hm : 0 < m)
    (hq : 0 < q) (hs : (q : ℝ)⁻¹ ≤ 1/10) (hr : 0 < r) (hd : (r : ℝ)⁻¹ ≤ d)
    (c v : Site) (e : Near → Heights q) :
    Letter.White.Test ν (2*m) d c L v (cells c L v q r)
      (group c L v q r false) (group c L v q r true)
      (amplitude ν L m e) (Height.panel (rooms c L v q) (tag c L v q) m e) := by
  constructor
  · let : DecidableEq (Fine q r) := Classical.decEq _
    refine Finset.eq_univ_of_forall fun j => Finset.mem_union.mpr ?_
    rw [mem_group,mem_group]
    exact (Bool.eq_false_or_eq_true _).symm
  · exact Finset.disjoint_left.mpr fun _ hi hj => Bool.false_ne_true
      ((mem_group.mp hi).symm.trans (mem_group.mp hj))
  · exact cells_disjoint ..
  · exact cell_inside
  · exact fun _ _ hx _ hz => (cells_small hq hr hx hz).trans
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
  · exact fun _ hj => inner hq hs (mem_group.mp hj)
  · exact fun _ hj => outer (mem_group.mp hj)
  · intro j
    have hh := (e j.1 j.2.1).property.1
    unfold amplitude
    positivity
  · intro j
    rw [amplitude_sq hX hm]
    exact div_le_div_of_nonneg_right (by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left
        ((add_le_add le_rfl (e j.1 j.2.1).property.2).trans_eq one_add_one_eq_two) hm.le) hX.le
  · intro b
    cases b <;> exact grouped hr c L v q _
  intro b i _ x hx
  rw [weight m e b hx,amplitude_sq hX hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece
end
