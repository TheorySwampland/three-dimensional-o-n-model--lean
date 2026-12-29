module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separation of a rectangle after an arbitrary record of angles

Split the gap into four collars. Reading the first and the third one
reduces the information across the gap to one classical information
and to two averaged entropies, each across a read collar. All three are
linear in the longest side over the gap, for every placement of the
lattice and every record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Plane (layer sample record)
open Square (Frame Blocked level)

namespace Square

theorem level_inside {x y l t : ℝ} {z : ℂ} (h : InRectangle x y l t z) : level x y l t z ≤ 0 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))

theorem level_outside {x y l t d : ℝ} {z : ℂ} (h : Outside x y l t d z) : d ≤ level x y l t z := by
  rcases h with h | h | h | h
  · exact le_max_of_le_left (le_max_of_le_left (by linarith))
  · exact le_max_of_le_left (le_max_of_le_right (by linarith))
  · exact le_max_of_le_right (le_max_of_le_left (by linarith))
  · exact le_max_of_le_right (le_max_of_le_right (by linarith))

open Classical in
/-- The unread sites of a planar set at signed distance in a given range. -/
def part (V : Finset UniqueCFT.Entropy.Sweep.Site) (F : Frame) (I : Set ℝ) :
    Finset UniqueCFT.Entropy.Sweep.Site := {i ∈ V | F.u i ∈ I}

variable {V Z : Finset UniqueCFT.Entropy.Sweep.Site} {F : Frame} {I J : Set ℝ}
  {i : UniqueCFT.Entropy.Sweep.Site}

theorem mem_part : i ∈ part V F I ↔ i ∈ V ∧ F.u i ∈ I := by simp [part]

theorem part_subset : part V F I ⊆ V := fun _ h => (mem_part.mp h).1

theorem part_apart (h : Disjoint I J) : Disjoint (part V F I) (part V F J) :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp h (mem_part.mp hi).2 (mem_part.mp hj).2

theorem part_read : part (V \ Z) F I ⊆ V ∧ Disjoint Z (part (V \ Z) F I) :=
  ⟨part_subset.trans Finset.sdiff_subset, (Finset.subset_sdiff.mp part_subset).2.symm⟩

theorem part_cover (hz : Z ⊆ V) (a b : ℝ) :
    Z ∪ part (V \ Z) F (Set.Ioc a b) ∪ part (V \ Z) F (Set.Iic a) ∪ part (V \ Z) F (Set.Ioi b ∩ Set.Ioi a) = V := by
  ext i
  have h := @hz i
  simp only [Finset.mem_union, mem_part, Finset.mem_sdiff, Set.mem_Ioc, Set.mem_Iic, Set.mem_Ioi,
    Set.mem_inter_iff]
  have h₁ := le_or_gt (F.u i) a
  have h₂ := le_or_gt (F.u i) b
  tauto

/-- Averaged entropy of an enlarged rectangle after reading the next collar. -/
theorem Frame.inside (F : Frame) {n : ℕ} {C K e a : ℝ} (he : 192 < e) (hC : 0 ≤ C)
    (hB : Blocked n C) (hK : 0 ≤ K)
    (hA : ∀ Z A B : Finset UniqueCFT.Entropy.Sweep.Site, ∀ T, Cut n Z A B T →
      record n Z A ≤ K * (1 + cmi (sample n) (flat Z) (flat A) (flat B) +
        cmi (sample n) (flat Z) (flat A ∪ flat B) T))
    (ha : 0 ≤ a) (hn : (F.grow ha).extent (18 * ((F.grow ha).size + e)) ≤ n)
    {Z : Finset UniqueCFT.Entropy.Sweep.Site} (hz : Z ⊆ layer n) :
    record n (Z ∪ part (layer n \ Z) F (Set.Ioc a (a + e))) (part (layer n \ Z) F (Set.Iic a)) ≤
      K * (1 + 2 * (5 * 1028 ^ 2 * C)) * (1 + (F.size + 2 * a) / e) := by
  rw [← F.grow_size ha]
  refine (F.grow ha).area he hC hB hK hA hn
    (Finset.disjoint_union_left.mpr ⟨part_read.2, part_apart ?_⟩)
    (Finset.disjoint_union_left.mpr ⟨part_read.2, part_apart ?_⟩)
    (part_apart ?_) (part_cover hz a (a + e)) ?_ ?_
  · exact Set.disjoint_left.mpr fun _ h h' => (not_lt.mpr h') h.1
  · exact Set.disjoint_left.mpr fun _ h h' => (not_lt.mpr h.2) h'.1
  · exact Set.disjoint_left.mpr fun _ h h' => (not_lt.mpr h) h'.2
  · intro i hi
    rw [F.grow_u]
    exact sub_nonpos.mpr (mem_part.mp hi).2
  · intro i hi
    rw [F.grow_u]
    have h : a + e < F.u i := (mem_part.mp hi).2.1
    linarith only [h]

/-- The estimate in one cube, with the gap divided into collars of width e. -/
theorem Frame.separated (F : Frame) {n : ℕ} {C K e : ℝ} (he : 192 < e) (hC : 0 ≤ C)
    (hB : Blocked n C) (hK : 0 ≤ K)
    (hA : ∀ Z A B : Finset UniqueCFT.Entropy.Sweep.Site, ∀ T, Cut n Z A B T →
      record n Z A ≤ K * (1 + cmi (sample n) (flat Z) (flat A) (flat B) +
        cmi (sample n) (flat Z) (flat A ∪ flat B) T))
    (h2 : 0 ≤ 2 * e) (hn : F.extent (18 * (F.size + e)) ≤ n)
    (hn₀ : (F.grow le_rfl).extent (18 * ((F.grow le_rfl).size + e)) ≤ n)
    (hn₂ : (F.grow h2).extent (18 * ((F.grow h2).size + e)) ≤ n)
    {Z P Q : Finset UniqueCFT.Entropy.Sweep.Site} (hz : Z ⊆ layer n) (hp : P ⊆ layer n \ Z)
    (hq : Q ⊆ layer n \ Z) (hP : ∀ i ∈ P, F.u i ≤ 0) (hQ : ∀ i ∈ Q, 4 * e ≤ F.u i) :
    info (record n) Z P Q ≤
      (5 * 1028 ^ 2 * C + 7 * (K * (1 + 2 * (5 * 1028 ^ 2 * C)))) * (1 + F.size / e) := by
  have hr : 0 ≤ F.size / e := div_nonneg F.size_nonneg (by linarith only [he])
  have hG : 0 ≤ K * (1 + 2 * (5 * 1028 ^ 2 * C)) := by positivity
  have h₂ := F.inside he hC hB hK hA le_rfl hn₀ hz
  have h₃ := F.inside he hC hB hK hA h2 hn₂ hz
  have hPA : P ⊆ part (layer n \ Z) F (Set.Iic 0) := fun i hi => mem_part.mpr ⟨hp hi, hP i hi⟩
  have hsub {I J : Set ℝ} (h : I ⊆ J) : part (layer n \ Z) F I ⊆ part (layer n \ Z) F J :=
    fun i hi => mem_part.mpr ⟨(mem_part.mp hi).1, h (mem_part.mp hi).2⟩
  have hAW := hsub (Set.Iic_subset_Iic.mpr h2)
  have hCW := hsub (show Set.Ioc 0 (0 + e) ⊆ Set.Iic (2 * e) from
    fun s hs => hs.2.trans (by linarith only [he]))
  have hWQ : Disjoint (part (layer n \ Z) F (Set.Iic (2 * e))) Q :=
    Finset.disjoint_left.mpr fun i h h' => by
      have h₁ : F.u i ≤ 2 * e := (mem_part.mp h).2
      linarith only [h₁, hQ i h', he]
  have hDQ : Disjoint (part (layer n \ Z) F (Set.Ioc (2 * e) (2 * e + e))) Q :=
    Finset.disjoint_left.mpr fun i h h' => by
      have h₁ : F.u i ≤ 2 * e + e := (mem_part.mp h).2.2
      linarith only [h₁, hQ i h', he]
  have hWD : Disjoint (part (layer n \ Z) F (Set.Iic (2 * e)))
      (part (layer n \ Z) F (Set.Ioc (2 * e) (2 * e + e))) :=
    part_apart (Set.disjoint_left.mpr fun _ h h' => (not_lt.mpr h) h'.1)
  have hAC : Disjoint (part (layer n \ Z) F (Set.Iic 0)) (part (layer n \ Z) F (Set.Ioc 0 (0 + e))) :=
    part_apart (Set.disjoint_left.mpr fun _ h h' => (not_lt.mpr h) h'.1)
  have hmono := (Plane.record_law n).mono hz hPA (Finset.Subset.refl Q) (hWQ.mono_left hAW)
  have hread := two_readings hz part_subset part_subset hq hAW hCW hAC hWD hWQ hDQ
  have h₁ := F.planar he hC hB hn hz part_read.1 part_read.1 part_read.2
    part_read.2 (hWD.mono_left hCW) (fun _ => e) (fun _ _ => le_rfl)
    (fun _ _ => by linarith only [F.size_nonneg, he])
    (fun i h => by
      obtain ⟨h₁, h₂⟩ := (mem_part.mp h).2
      exact abs_le.mpr ⟨by linarith only [h₁, he], by linarith only [h₂]⟩)
    (fun i h j h' => by
      have h₁ := (mem_part.mp h).2.2
      have h₂ := (mem_part.mp h').2.1
      linarith only [h₁, h₂])
  have hsize : 1 + (F.size + 2 * (2 * e)) / e ≤ 5 * (1 + F.size / e) := by
    have : 2 * (2 * e) / e = 4 := by
      have : e ≠ 0 := by linarith only [he]
      field_simp
      norm_num
    rw [add_div, this]
    linarith only [hr]
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left hsize hG)
  rw [mul_zero, add_zero] at h₂
  linarith only [hmono, hread, h₁, h₂, h₄]

end Square

/-- The bound for one block and the amplitude estimate give the
separation of rectangles, uniformly in the frame and in the record. -/
theorem rectangle_of (hA : Amplitude) (hB : Block) : Rectangle := by
  obtain ⟨K, hK, hA⟩ := hA
  obtain ⟨C, hC, hB⟩ := hB 2 1
  refine ⟨4 * (5 * 1028 ^ 2 * C + 7 * (K * (1 + 2 * (5 * 1028 ^ 2 * C)))), 800, by positivity,
    by norm_num, .of_forall fun ω => ?_⟩
  intro x y l t d hl ht hm hd hd₀
  let F : Frame := ⟨ω, x, y, l, t, hl, ht⟩
  have h2 : 0 ≤ 2 * (d / 4) := by positivity
  have hs : F.size = max l t := rfl
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (F.extent (18 * (F.size + d / 4))),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      ((F.grow le_rfl).extent (18 * ((F.grow le_rfl).size + d / 4))),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      ((F.grow h2).extent (18 * ((F.grow h2).size + d / 4)))] with n hn hn₀ hn₂
  intro Z P Q hz hp hq _ hP hQ
  have h := F.separated (by linarith) hC (fun s o hs ho J P Q => hB n s o hs ho J P Q) hK
    (fun Z A B T => hA n Z A B T) h2 hn hn₀ hn₂ hz hp hq (fun i hi => Square.level_inside (hP i hi))
    (fun i hi => by
      rw [mul_div_cancel₀ d four_ne_zero]
      exact Square.level_outside (hQ i hi))
  refine h.trans ?_
  have hG : 0 ≤ 5 * 1028 ^ 2 * C + 7 * (K * (1 + 2 * (5 * 1028 ^ 2 * C))) := by positivity
  generalize 5 * 1028 ^ 2 * C + 7 * (K * (1 + 2 * (5 * 1028 ^ 2 * C))) = G at hG ⊢
  have hr : 0 ≤ max l t / d := div_nonneg hm.le hd.le
  have hq : F.size / (d / 4) = 4 * (max l t / d) := by rw [hs]; field_simp
  rw [hq, mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [hr]) hG

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior
end
