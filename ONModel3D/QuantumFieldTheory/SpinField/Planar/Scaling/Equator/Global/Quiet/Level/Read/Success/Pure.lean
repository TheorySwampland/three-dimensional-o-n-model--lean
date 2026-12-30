module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Actual
import Mathlib.Tactic.Linarith

/-! After reading a fixed digit word the record is pure. The
entropy of the remaining exterior can be paid on the interior
side of the cut, where the contraction is absent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success

open Strong Mix
open Equator.Prior (Cut)
open Equator.Plane (layer block block_mono block_union block_sdiff block_disjoint)
open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord.Algebra

variable {n k : ℕ} {Z A B : Finset Sweep.Site}
    {hz : Z ⊆ layer n} {ha : A ⊆ layer n} {hb : B ⊆ layer n}

private theorem region_eq {α : Type*} [DecidableEq α] {U s t : Finset α}
    {hs : s ⊆ U} {ht : t ⊆ U} (he : s = t) : Region hs = Region ht := by
  subst t
  rfl

theorem part_join (ha : A ⊆ layer n) (hb : B ⊆ layer n) (hd : Disjoint A B) :
    join (part k ha) (part k hb) = part k (Finset.union_subset ha hb) := by
  rw [part,part,part,Region.disjoint_join (block_disjoint k hd)]
  exact region_eq (block_union k A B).symm

theorem part_dual (ha : A ⊆ layer n) :
    (part k ha).commutant = part k (Finset.sdiff_subset : layer n \ A ⊆ layer n) := by
  rw [part,part,Region.commutant]
  exact region_eq (block_sdiff k _ _).symm

theorem part_mono (h : A ⊆ B) : part k ha ≤ part k hb :=
  Region.mono (block_mono le_rfl h)

theorem part_same (h : A = B) : part k ha = part k hb := by
  subst B
  rfl

theorem entropy_port (hz : Z ⊆ layer n) (z : Register k Z) (x : Space n k) :
    Event.entropy (part k hz) (port k hz z x) ≤ 0 := by
  let e := Fintype.equivFin (Register k Z)
  let c := Region.chart (block_mono (le_refl k) hz)
  have he : c.unit (e z) (e z) = port k hz z := by
    change (Region.matrixEquiv (block_mono (le_refl k) hz)
      (Matrix.reindex e.symm e.symm (Matrix.single (e z) (e z) 1))).val = _
    rw [Region.matrixEquiv_apply,port,recordProjection]
    congr 1
    ext i j
    simp only [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,Matrix.single_apply,
      e.injective.eq_iff]
  rw [Event.entropy,Event.label,sub_nonpos,← he]
  refine (diagonal (Region.factor _) c.spectrum _).trans_eq ?_
  rw [Finset.sum_eq_single (e z)]
  · change Real.negMulLog (‖c.unit (e z) (e z) (c.unit (e z) (e z) x)‖^2) = _
    rw [← mul_apply_eq_comp,c.unit_mul,ite_eq_left rfl]
  · intro i _ hi
    change Real.negMulLog (‖c.unit i i (c.unit (e z) (e z) x)‖^2) = _
    rw [← mul_apply_eq_comp,c.unit_mul,ite_eq_right hi]
    simp
  · simp

theorem value_swap (hd : Disjoint A B) (x : Space n k) :
    value (part k ha) (part k hb) x = value (part k hb) (part k ha) x := by
  by_cases hx : x = 0
  · simp [hx,value_zero]
  rw [value,value,mutual_swap (norm_direction hx) (part_apart hd)]

theorem value_nonneg (ha : A ⊆ layer n) (hb : B ⊆ layer n) (x : Space n k) :
    0 ≤ value (part k ha) (part k hb) x := by
  by_cases hx : x = 0
  · simp [hx,value_zero]
  exact mul_nonneg (sq_nonneg _) (mutual_nonneg (norm_direction hx) _ _)

theorem value_mono {C : Finset Sweep.Site} {hc : C ⊆ layer n} (h : B ⊆ C)
    (hd : Disjoint A C) (x : Space n k) :
    value (part k ha) (part k hb) x ≤ value (part k ha) (part k hc) x :=
  sub_nonneg.mp (gain_nonneg (part_factor k ha) (part_mono h) (part_apart hd) x)

theorem subadditive (ha : A ⊆ layer n) (hb : B ⊆ layer n) (hd : Disjoint A B) (x : Space n k) :
    Event.entropy (part k (Finset.union_subset ha hb)) x ≤
      Event.entropy (part k ha) x + Event.entropy (part k hb) x := by
  have h := value_nonneg ha hb x
  rw [value_finite (part_factor k ha) (part_factor k hb) (part_apart hd),part_join ha hb hd] at h
  simp only [Event.entropy,Event.label]
  linarith only [h]

private theorem full_info (hd : Disjoint A B) (hu : A ∪ B = layer n) (x : Space n k) :
    value (part k ha) (part k hb) x = 2 * Event.entropy (part k ha) x := by
  have he : (part k ha).commutant = part k hb := by
    rw [part_dual]
    apply part_same
    rw [← hu]
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_union]
    grind [Finset.disjoint_left]
  rw [← he,Event.entropy_eq (part_factor k ha),value,mul_left_comm 2]
  by_cases hx : x = 0
  · simp [hx]
  rw [(part_factor k ha).full_information (norm_direction hx)]

theorem entropy_compl (hd : Disjoint A B) (hu : A ∪ B = layer n) (x : Space n k) :
    Event.entropy (part k ha) x = Event.entropy (part k hb) x := by
  have he := value_swap (ha := ha) (hb := hb) hd x
  rw [full_info hd hu,full_info hd.symm ((Finset.union_comm B A).trans hu)] at he
  exact mul_left_cancel₀ two_ne_zero he

theorem entropy_outer (hd : Disjoint Z A) (hbz : Disjoint (Z ∪ A) B)
    (hu : Z ∪ A ∪ B = layer n) (z : Register k Z) (x : Space n k) :
    Event.entropy (part k hb) (port k hz z x) ≤ Event.entropy (part k ha) (port k hz z x) := by
  rw [← entropy_compl (ha := Finset.union_subset hz ha) hbz hu]
  exact (subadditive hz ha hd _).trans (add_le_of_nonpos_left (entropy_port hz z x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success
end
