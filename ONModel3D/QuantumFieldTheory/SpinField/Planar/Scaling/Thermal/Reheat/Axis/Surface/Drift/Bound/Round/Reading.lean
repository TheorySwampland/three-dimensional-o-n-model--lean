module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Round.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Square.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Round.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from conditional information on the two circular collars to the separated planar estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Round

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Equator.Prior (flat)
open Equator.Plane (layer)
open Equator.Loop.Time.Bound.Round
variable {β : ℝ}

theorem inside (F : Equator.Loop.Time.Bound.Round.Frame) {n : ℕ} {C K e a : ℝ} (he : 192 < e) (hC : 0 ≤ C)
    (hB : Surface.Square.Blocked β n C) (hK : 0 ≤ K)
    (hA : ∀ Z A B : Finset UniqueCFT.Entropy.Sweep.Site, ∀ T, Equator.Prior.Cut n Z A B T →
      Surface.record β n Z A ≤ K * (1 + Equator.Prior.cmi (Surface.sample β n) (flat Z) (flat A) (flat B) +
        Equator.Prior.cmi (Surface.sample β n) (flat Z) (flat A ∪ flat B) T))
    (ha : 0 ≤ a) (hn : (F.grow ha).extent (18 * ((F.grow ha).size + e)) ≤ n)
    {Z : Finset UniqueCFT.Entropy.Sweep.Site} (hz : Z ⊆ layer n) :
    Surface.record β n (Z ∪ part (layer n \ Z) F (Set.Ioc a (a + e))) (part (layer n \ Z) F (Set.Iic a)) ≤
      K * (1 + 2 * (5 * 1028 ^ 2 * C)) * (1 + (F.size + 2 * a) / e) := by
  rw [← F.grow_size ha]
  refine area (F.grow ha) he hC hB hK hA hn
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
theorem separated (F : Equator.Loop.Time.Bound.Round.Frame) {n : ℕ} {C K e : ℝ} (he : 192 < e) (hC : 0 ≤ C)
    (hB : Surface.Square.Blocked β n C) (hK : 0 ≤ K)
    (hA : ∀ Z A B : Finset UniqueCFT.Entropy.Sweep.Site, ∀ T, Equator.Prior.Cut n Z A B T →
      Surface.record β n Z A ≤ K * (1 + Equator.Prior.cmi (Surface.sample β n) (flat Z) (flat A) (flat B) +
        Equator.Prior.cmi (Surface.sample β n) (flat Z) (flat A ∪ flat B) T))
    (h2 : 0 ≤ 2 * e) (hn : F.extent (18 * (F.size + e)) ≤ n)
    (hn₀ : (F.grow le_rfl).extent (18 * ((F.grow le_rfl).size + e)) ≤ n)
    (hn₂ : (F.grow h2).extent (18 * ((F.grow h2).size + e)) ≤ n)
    {Z P Q : Finset UniqueCFT.Entropy.Sweep.Site} (hz : Z ⊆ layer n) (hp : P ⊆ layer n \ Z)
    (hq : Q ⊆ layer n \ Z) (hP : ∀ i ∈ P, F.u i ≤ 0) (hQ : ∀ i ∈ Q, 4 * e ≤ F.u i) :
    info (Surface.record β n) Z P Q ≤
      (5 * 1028 ^ 2 * C + 7 * (K * (1 + 2 * (5 * 1028 ^ 2 * C)))) * (1 + F.size / e) := by
  have hr : 0 ≤ F.size / e := div_nonneg F.size_nonneg (by linarith only [he])
  have hG : 0 ≤ K * (1 + 2 * (5 * 1028 ^ 2 * C)) := by positivity
  have h₂ := inside F he hC hB hK hA le_rfl hn₀ hz
  have h₃ := inside F he hC hB hK hA h2 hn₂ hz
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
  have hmono := (Surface.record_law β n).mono hz hPA (Finset.Subset.refl Q) (hWQ.mono_left hAW)
  have hread := Surface.Square.two_readings β hz part_subset part_subset hq hAW hCW hAC hWD hWQ hDQ
  have h₁ := planar F he hC hB hn hz part_read.1 part_read.1 part_read.2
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Round
end
