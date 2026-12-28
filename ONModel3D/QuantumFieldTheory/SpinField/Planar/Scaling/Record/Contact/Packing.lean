module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Grid
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! Packing numbers for the common sites. Two meetings at an
intermediate distance consume at least one unit of extra packing
number upon refinement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Metric Critical
open scoped NNReal ENNReal

/-- Number of meetings that can be chosen with disjoint radius-t boxes. -/
@[expose] noncomputable def packing (t : ℕ) (S : Finset Site) : ℕ :=
  (packingNumber (2 * (t : ℝ≥0)) (S : Set Site)).toNat

/-- No meeting distances strictly above 4t and at most s. -/
@[expose] def Apart (s t : ℕ) (S : Finset Site) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 4 * t ∨ (s : ℝ) < dist x y

variable {s t : ℕ} {S : Finset Site}

private theorem finite_packing (t : ℕ) (S : Finset Site) :
    packingNumber (2 * (t : ℝ≥0)) (S : Set Site) ≠ ⊤ :=
  ne_of_lt ((packingNumber_le_encard_self _).trans_lt (by simp))

theorem packing_le (t : ℕ) (S : Finset Site) : packing t S ≤ S.card := by
  apply ENat.toNat_le_of_le_natCast
  simpa only [Set.encard_coe_eq_coe_finsetCard] using
    (packingNumber_le_encard_self (ε := 2 * (t : ℝ≥0)) (S : Set Site))

theorem one_le_packing (t : ℕ) (h : S.Nonempty) : 1 ≤ packing t S := by
  have hh : 0 < packingNumber (2 * (t : ℝ≥0)) (S : Set Site) :=
    packingNumber_pos_iff.mpr h
  have hv : (0 : ℕ∞) < (packing t S : ℕ∞) := by
    rwa [packing,ENat.natCast_toNat (finite_packing t S)]
  exact_mod_cast hv

theorem packing_cover {Z : Finset Site} (h : ∀ x ∈ S, ∃ z ∈ Z, x - z ∈ box t) :
    packing t S ≤ Z.card := by
  have hc : IsCover (t : ℝ≥0) (S : Set Site) (Z : Set Site) := by
    intro x hx
    obtain ⟨z,hz,he⟩ := h x hx
    refine ⟨z,hz,?_⟩
    change edist x z ≤ ↑(t : ℝ≥0)
    rw [edist_dist,dist_eq_norm]
    simpa using ENNReal.ofReal_le_ofReal (mem_box_norm.mp he)
  apply ENat.toNat_le_of_le_natCast
  exact (packingNumber_two_mul_le_externalCoveringNumber _ _).trans
    (hc.externalCoveringNumber_le_encard.trans_eq (Set.encard_coe_eq_coe_finsetCard Z))

theorem packing_anti (S : Finset Site) (h : t ≤ s) : packing s S ≤ packing t S := by
  apply ENat.toNat_le_toNat _ (finite_packing t S)
  have hv : (↑(2 * (t:ℝ≥0)) : ℝ≥0∞) ≤ ↑(2 * (s:ℝ≥0)) := by gcongr
  exact (encard_maximalSeparatedSet (finite_packing s S)).symm.le.trans
    ((isSeparated_maximalSeparatedSet.anti hv).encard_le_packingNumber maximalSeparatedSet_subset)

private theorem covered (h : t ≤ s) (hp : packing t S ≤ packing s S) :
    ∀ x ∈ S, ∃ z ∈ maximalSeparatedSet (2 * (s : ℝ≥0)) (S : Set Site),
      dist x z ≤ 2 * t := by
  let Z := maximalSeparatedSet (2 * (s : ℝ≥0)) (S : Set Site)
  have hv : (↑(2 * (t:ℝ≥0)) : ℝ≥0∞) ≤ ↑(2 * (s:ℝ≥0)) := by gcongr
  have hh : IsSeparated (2 * (t : ℝ≥0)) Z := isSeparated_maximalSeparatedSet.anti hv
  intro x hx
  by_contra! hn
  have he : x ∉ Z := fun hw => (not_lt_of_ge (by rw [dist_self]; positivity)) (hn x hw)
  have hs : IsSeparated (2 * (t : ℝ≥0)) (insert x Z) :=
    (isSeparated_insert_of_notMem he).mpr ⟨hh,fun z hz => by
      rw [edist_dist]
      simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : 0 ≤ 2*(t:ℝ))).mpr (hn z hz)⟩
  have hu := hs.encard_le_packingNumber
    (show insert x Z ⊆ (S : Set Site) from Set.insert_subset hx maximalSeparatedSet_subset)
  have hu' : packingNumber (2 * (t : ℝ≥0)) (S : Set Site) ≤ Z.encard := by
    have hb := Nat.cast_le (α := ℕ∞) |>.mpr hp
    rwa [packing,packing,ENat.natCast_toNat (finite_packing t S),
      ENat.natCast_toNat (finite_packing s S),← encard_maximalSeparatedSet (finite_packing s S)] at hb
  rw [Set.encard_insert_of_notMem he] at hu
  exact ((ENat.lt_add_one_iff (show Z.encard ≠ ⊤ by
    rw [show Z.encard = _ from encard_maximalSeparatedSet (finite_packing s S)]
    exact finite_packing s S)).mpr le_rfl).not_ge (hu.trans hu')

theorem apart_of_packing (h : 4*t ≤ s) (hp : packing t S ≤ packing s S) :
    Apart s t S := by
  intro x hx y hy
  obtain ⟨z,hz,hxz⟩ := covered (by omega) hp x hx
  obtain ⟨w,hw,hyw⟩ := covered (by omega) hp y hy
  by_cases he : z = w
  · subst w
    left
    linarith only [dist_triangle_right x y z,hxz,hyw]
  right
  have hd := isSeparated_maximalSeparatedSet hz hw he
  change (↑(2 * (s:ℝ≥0)) : ℝ≥0∞) < edist z w at hd
  rw [edist_dist] at hd
  have hq : 2 * (s : ℝ) < dist z w := by
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp
    simpa using hd
  rw [dist_comm x z] at hxz
  have hh : 4 * (t:ℝ) ≤ s := by exact_mod_cast h
  linarith only [hq,dist_triangle z x w,dist_triangle x y w,hxz,hyw,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
