module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Separate.Planar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Square.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Separate.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Read the two inner bands in order. Both exposed sheets have
room for the same blocks, regardless of the surrounding record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Separate

open StatisticalMechanics UniqueCFT.Entropy UniqueCFT.Entropy.Partition
open Equator.Plane (layer place)
open Equator.Prior (flat)
open Equator.Rim.Separate hiding charge collar inner planar upper
open Equator.Arm.Opening.Guard (flat_mem)
open Surface.Square (Blocked)

variable {β : ℝ} {n k : ℕ} {l C K : ℝ} {a : Site} {Z A B : Finset Sweep.Site}

theorem collar (ha₀ : a 0 = 0) (hb : Blocked β n C) (hc : 0 ≤ C) (hl : 1 ≤ l)
    (hz : Z ⊆ layer n) (ha : A ⊆ layer n \ Z) (ne : A.Nonempty)
    (hA : ∀ i ∈ A, ‖place i‖ + 34*l ≤ n ∧ ‖place i - a‖ + 18*l ≤ k*l)
    (hgap : ∀ i ∈ layer n, ∀ j ∈ A, |(i 0 : ℝ) - j 0| + |(i 1 : ℝ) - j 1| ≤ 32*l →
      i ∈ Z ∪ A)
    (hK : 0 ≤ K)
    (hamp : ∀ Z A B : Finset Sweep.Site, ∀ T, Equator.Prior.Cut n Z A B T →
      record β n Z A ≤ K * (1 + Equator.Prior.cmi (sample β n) (flat Z) (flat A) (flat B) +
        Equator.Prior.cmi (sample β n) (flat Z) (flat A ∪ flat B) T)) :
    record β n Z A ≤ K * (1 + (columns k).card * C + (columns k).card * C) := by
  let B := layer n \ (Z ∪ A)
  have cut := Equator.Arm.Opening.Guard.roof hz ha (show 2 ≤ 16*l by linarith only [hl])
    (fun i hi j hj h => hgap i hi j hj (by linarith only [h]))
  have hfar : ∀ i ∈ B, ∀ j ∈ A, 32*l ≤ |(i 0 : ℝ) - j 0| + |(i 1 : ℝ) - j 1| := by
    intro i hi j hj
    obtain ⟨h, h'⟩ := Finset.mem_sdiff.mp hi
    exact le_of_not_ge fun h₀ => h' (hgap i h j hj h₀)
  have hr : Room n k l a (flat A) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := flat_mem.mp hx
    obtain ⟨h₁, h₂⟩ := hA i hi
    exact ⟨by linarith only [h₁, hl], by linarith only [h₂, hl]⟩
  have ha' := ha.trans Finset.sdiff_subset
  have hb' : B ⊆ layer n := Finset.sdiff_subset
  have h₁ := planar ha₀ hb hc hl hz ha' hb' cut.left.symm cut.right.symm hr hfar
  have h₂ := upper ha₀ ne hb hc hl hz ha' hb' cut.left.symm cut.right.symm (room_shell ne hl hA) hfar
  refine (hamp _ _ _ _ cut).trans (mul_le_mul_of_nonneg_left ?_ hK)
  exact add_le_add (add_le_add le_rfl h₁) h₂

theorem inner (ha₀ : a 0 = 0) (hb : Blocked β n C) (hc : 0 ≤ C) (hl : 1 ≤ l)
    (hz : Z ⊆ layer n) (ha : A ⊆ layer n \ Z) (hne : A.Nonempty)
    (hA : ∀ i ∈ A, ‖place i‖ + 140*l ≤ n ∧ ‖place i - a‖ + 120*l ≤ k*l)
    (hK : 0 ≤ K)
    (hamp : ∀ Z P Q : Finset Sweep.Site, ∀ T, Equator.Prior.Cut n Z P Q T →
      record β n Z P ≤ K * (1 + Equator.Prior.cmi (sample β n) (flat Z) (flat P) (flat Q) +
        Equator.Prior.cmi (sample β n) (flat Z) (flat P ∪ flat Q) T))
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 64*l) :
    record β n (Z ∪ band n Z A (Set.Ioc r (r+32*l))) (band n Z A (Set.Iic r)) ≤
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

theorem charge (ha₀ : a 0 = 0) (hb : Blocked β n C) (hc : 0 ≤ C) (hl : 1 ≤ l)
    (hz : Z ⊆ layer n) (ha : A ⊆ layer n \ Z) (hb' : B ⊆ layer n \ Z) (hne : A.Nonempty)
    (hA : ∀ i ∈ A, ‖place i‖ + 140*l ≤ n ∧ ‖place i - a‖ + 120*l ≤ k*l)
    (hsep : ∀ y ∈ B, 128*l ≤ radius A y)
    (hK : 0 ≤ K)
    (hamp : ∀ Z P Q : Finset Sweep.Site, ∀ T, Equator.Prior.Cut n Z P Q T →
      record β n Z P ≤ K * (1 + Equator.Prior.cmi (sample β n) (flat Z) (flat P) (flat Q) +
        Equator.Prior.cmi (sample β n) (flat Z) (flat P ∪ flat Q) T)) :
    info (record β n) Z A B ≤ (columns k).card * C +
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
  have hmono := (record_law β n).mono hz hAL (Finset.Subset.refl B) (hWB.mono_left hLW)
  have hread := Square.two_readings β hz band_sub band_sub hb' hLW hEW hLE hWD hWB hDB
  have hr : Room n k l a (flat E) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Equator.Arm.Opening.Guard.flat_mem.mp hx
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Separate
end
