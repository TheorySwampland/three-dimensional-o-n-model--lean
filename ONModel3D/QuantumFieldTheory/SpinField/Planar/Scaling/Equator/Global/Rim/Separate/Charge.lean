module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Separate.Read
import Mathlib.Tactic.Linarith

/-! # Conditional information for two separated planar sets

We read a first collar of width 32l at level zero, then a second at
level 64l. The first region need not be connected. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate

open StatisticalMechanics UniqueCFT.Entropy UniqueCFT.Entropy.Partition
open Plane (place layer sample record)
open Prior (flat)
open Prior.Square (Blocked)

variable {n k : ℕ} {l C K : ℝ} {a : Site} {Z A B : Finset Sweep.Site}

theorem charge (ha₀ : a 0 = 0) (hb : Blocked n C) (hc : 0 ≤ C) (hl : 1 ≤ l)
    (hz : Z ⊆ layer n) (ha : A ⊆ layer n \ Z) (hb' : B ⊆ layer n \ Z) (hne : A.Nonempty)
    (hA : ∀ i ∈ A, ‖place i‖ + 140*l ≤ n ∧ ‖place i - a‖ + 120*l ≤ k*l)
    (hsep : ∀ y ∈ B, 128*l ≤ radius A y)
    (hK : 0 ≤ K)
    (hamp : ∀ Z P Q : Finset Sweep.Site, ∀ T, Prior.Cut n Z P Q T →
      record n Z P ≤ K * (1 + Prior.cmi (sample n) (flat Z) (flat P) (flat Q) +
        Prior.cmi (sample n) (flat Z) (flat P ∪ flat Q) T)) :
    info (record n) Z A B ≤ (columns k).card * C +
      3 * (K * (1 + (columns k).card * C + (columns k).card * C)) := by
  let L := band n Z A (Set.Iic 0)
  let E := band n Z A (Set.Ioc 0 (0+32*l))
  let W := band n Z A (Set.Iic (64*l))
  let D := band n Z A (Set.Ioc (64*l) (64*l+32*l))
  have hAL : A ⊆ L := fun x hx => mem_band.mpr ⟨ha hx, (radius_zero hx).le⟩
  have hLW : L ⊆ W := by
    intro x hx
    have h : radius A x ≤ 0 := (mem_band.mp hx).2
    exact mem_band.mpr ⟨(mem_band.mp hx).1, show radius A x ≤ 64*l by linarith only [h, hl]⟩
  have hEW : E ⊆ W := by
    intro x hx
    have h := (mem_band.mp hx).2.2
    exact mem_band.mpr ⟨(mem_band.mp hx).1, show radius A x ≤ 64*l by linarith only [h, hl]⟩
  have hLE : Disjoint L E := band_away (Set.disjoint_left.mpr fun _ h h' => (not_lt.mpr h) h'.1)
  have hWD : Disjoint W D := band_away (Set.disjoint_left.mpr fun _ h h' => (not_lt.mpr h) h'.1)
  have hWB : Disjoint W B := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have h : radius A x ≤ 64*l := (mem_band.mp hx).2
    linarith only [h, hl, hsep x hy]
  have hDB : Disjoint D B := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have h := (mem_band.mp hx).2.2
    linarith only [h, hl, hsep x hy]
  have hmono := (Plane.record_law n).mono hz hAL (Finset.Subset.refl B) (hWB.mono_left hLW)
  have hread := Prior.Square.two_readings hz band_sub band_sub hb' hLW hEW hLE hWD hWB hDB
  have hr : Room n k l a (flat E) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Arm.Opening.Guard.flat_mem.mp hx
    have h := (mem_band.mp hi).2.2
    obtain ⟨h₁, h₂⟩ := room_of_radius hl hne hA
      (show radius A i ≤ 96*l by linarith only [hl, h])
    exact ⟨by linarith only [h₁, hl], by linarith only [h₂, hl]⟩
  have hcost := planar (A := E) (B := D) ha₀ hb hc hl hz (band_sub.trans Finset.sdiff_subset)
    (band_sub.trans Finset.sdiff_subset) band_record.symm band_record.symm hr
    (show ∀ y ∈ D, ∀ x ∈ E, 32*l ≤ |(y 0 : ℝ) - x 0| + |(y 1 : ℝ) - x 1| from by
      intro y hy x hx
      linarith only [(mem_band.mp hy).2.1, (mem_band.mp hx).2.2, radius_step A y x])
  have h₁ := inner ha₀ hb hc hl hz ha hne hA hK hamp (r := 0) le_rfl (by linarith only [hl])
  have h₂ := inner ha₀ hb hc hl hz ha hne hA hK hamp (r := 64*l) (by linarith only [hl]) le_rfl
  exact (hmono.trans hread).trans (by linarith only [hcost, h₁, h₂])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate
end
