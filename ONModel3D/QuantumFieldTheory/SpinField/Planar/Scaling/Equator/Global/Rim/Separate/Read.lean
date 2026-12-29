module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Separate.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Separate.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # The three charges for general separated subsets of a layer

Before invoking the second reading, evaluate the inner and the outer
collar with exactly the same choices of spatial scale and grid. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate

open StatisticalMechanics UniqueCFT.Entropy UniqueCFT.Entropy.Partition
open Plane (place layer sample record)
open Prior (flat)
open Prior.Square (Blocked)
open Arm.Opening.Guard (depth_attained depth_le)

variable {n k : ℕ} {l C K : ℝ} {a : Site} {Z A B : Finset Sweep.Site}

theorem room_of_radius (hl : 1 ≤ l) (hne : A.Nonempty)
    (h : ∀ i ∈ A, ‖place i‖ + 140*l ≤ n ∧ ‖place i - a‖ + 120*l ≤ k*l)
    {x : Sweep.Site} (hx : radius A x ≤ 96*l) :
    ‖place x‖ + 34*l ≤ n ∧ ‖place x - a‖ + 18*l ≤ k*l := by
  obtain ⟨j, hj, he⟩ := depth_attained (p := x 0) (q := x 1) hne
  rw [radius, he] at hx
  have hd : ‖place x - place j‖ ≤ 96*l := by
    refine (pi_norm_le_iff_of_nonneg (by linarith only [hl])).mpr fun t => ?_
    rw [Pi.sub_apply, Int.norm_eq_abs, Int.cast_sub]
    fin_cases t
    · change |((0 : ℤ) : ℝ) - ((0 : ℤ) : ℝ)| ≤ _
      rw [sub_self, abs_zero]
      linarith only [hl]
    · change |(x 0 : ℝ) - j 0| ≤ _
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans hx
    · change |(x 1 : ℝ) - j 1| ≤ _
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans hx
  have htri := norm_sub_norm_le (place x - a) (place j - a)
  rw [sub_sub_sub_cancel_right] at htri
  obtain ⟨hw, ha⟩ := h j hj
  exact ⟨by linarith only [hw, hd, hl, norm_sub_norm_le (place x) (place j)],
    by linarith only [ha, hd, hl, htri]⟩

/-- The sites up to level r after the next interval of width 32l has been read. -/
theorem inner (ha₀ : a 0 = 0) (hb : Blocked n C) (hc : 0 ≤ C) (hl : 1 ≤ l)
    (hz : Z ⊆ layer n) (ha : A ⊆ layer n \ Z) (hne : A.Nonempty)
    (hA : ∀ i ∈ A, ‖place i‖ + 140*l ≤ n ∧ ‖place i - a‖ + 120*l ≤ k*l)
    (hK : 0 ≤ K)
    (hamp : ∀ Z P Q : Finset Sweep.Site, ∀ T, Prior.Cut n Z P Q T →
      record n Z P ≤ K * (1 + Prior.cmi (sample n) (flat Z) (flat P) (flat Q) +
        Prior.cmi (sample n) (flat Z) (flat P ∪ flat Q) T))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 64*l) :
    record n (Z ∪ band n Z A (Set.Ioc r (r+32*l))) (band n Z A (Set.Iic r)) ≤
      K * (1 + (columns k).card * C + (columns k).card * C) := by
  have h₁ : A ⊆ band n Z A (Set.Iic r) :=
    fun x hx => mem_band.mpr ⟨ha hx, (radius_zero hx).le.trans hr⟩
  refine collar ha₀ hb hc hl (Finset.union_subset hz (band_sub.trans Finset.sdiff_subset))
    ?_ (hne.mono h₁) ?_ (fun _ => band_fill r) hK hamp
  · exact Finset.subset_sdiff.mpr ⟨band_sub.trans Finset.sdiff_subset,
      Finset.disjoint_union_right.mpr ⟨band_record.symm,
        band_away (Set.disjoint_left.mpr fun _ h h' => (not_lt.mpr h) h'.1)⟩⟩
  intro i hi
  exact room_of_radius hl hne hA (le_trans (show radius A i ≤ r from (mem_band.mp hi).2)
    (by linarith only [hr', hl]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate
end
