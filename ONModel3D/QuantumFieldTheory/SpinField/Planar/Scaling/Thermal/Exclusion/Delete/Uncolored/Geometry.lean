module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Geometry

/-! The comparison restores the whole exterior and the central hole
in one application. Their separate responses cost a fixed constant,
even when the ratio of the two radii diverges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed.Gap
open Arm (BondState connected)
open Bond (Sample)
open scoped Classical Topology
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal)
open NonGaussian.Threshold (betaChi_pos)
open LayerBridge.Twist (Separates)
open Stress.Fixed.Construction.WallGate.Angle (start stop)
variable {A Ω : Finset Site} {t L : ℕ}

def volume (t L : ℕ) := box (4 * L) \ box (4 * t)

def sites (t L : ℕ) := box L \ box (8 * t)

def outer (Ω : Finset Site) (L : ℕ) := Ω \ box (4 * L - 1)

def ends (Ω : Finset Site) (t L : ℕ) := box (4 * t + 1) ∪ outer Ω L

theorem sites_subset (t L : ℕ) : sites t L ⊆ volume t L :=
  Finset.sdiff_subset_sdiff (Critical.Cut.box_subset (by omega))
    (Critical.Cut.box_subset (by omega))

theorem end_disjoint (ht : 1 ≤ t) (hA : A ⊆ sites t L) (Ω : Finset Site) :
    Disjoint A (ends Ω t L) := by
  refine Finset.disjoint_left.mpr fun x hx he => ?_
  obtain ⟨hl,hr⟩ := Finset.mem_sdiff.mp (hA hx)
  rcases Finset.mem_union.mp he with hi | ho
  · exact hr (Critical.Cut.box_subset (by omega) hi)
  · exact (Finset.mem_sdiff.mp ho).2 (Critical.Cut.box_subset (by omega) hl)

private theorem middle {x y : Site} (ht : 1 ≤ t) (hL : 64 * t ≤ L)
    (hx : x ∈ Ω) (he : x ∉ ends Ω t L) (hd : ‖x - y‖ = 1) :
    x ∈ volume t L ∧ y ∈ volume t L := by
  have hin : x ∉ box (4 * t + 1) := fun h => he (Finset.mem_union_left _ h)
  have hout : x ∈ box (4 * L - 1) :=
    by_contra fun h => he (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩))
  have hx' : x ∈ volume t L := Finset.mem_sdiff.mpr
    ⟨Critical.Cut.box_subset (by omega) hout,fun h => hin (Critical.Cut.box_subset (by omega) h)⟩
  rw [Critical.mem_box_norm, Nat.cast_add, Nat.cast_one] at hin
  rw [Critical.mem_box_norm, Nat.cast_sub (by omega), Nat.cast_one] at hout
  refine ⟨hx',Finset.mem_sdiff.mpr ⟨Critical.mem_box_norm.mpr ?_, fun hm => ?_⟩⟩
  · linarith only [hout,hd,norm_sub_rev x y,norm_sub_norm_le y x]
  · linarith only [not_le.mp hin,hd,norm_sub_norm_le x y,Critical.mem_box_norm.mp hm]

def retained (t L : ℕ) (f : LatticeBond) : ℝ :=
  if f ∈ internalBonds (volume t L) then betaChi else 0

theorem retained_nonneg (t L : ℕ) : 0 ≤ retained t L :=
  fun _ => ite_nonneg betaChi_pos.le le_rfl

theorem retained_le (t L : ℕ) (f : LatticeBond) : retained t L f ≤ betaChi := by
  unfold retained
  split
  · exact le_rfl
  · exact betaChi_pos.le

theorem separates (ht : 1 ≤ t) (hL : 64 * t ≤ L) (hA : A ⊆ sites t L) (Ω : Finset Site) :
    Separates (start Ω) (stop Ω) (fun _ => betaChi) (fun f => retained t L f.val)
      (region Ω A) (region Ω (ends Ω t L))ᶜ (region Ω (ends Ω t L)) := by
  have hd := region_disjoint (Ω := Ω) (end_disjoint ht hA Ω)
  refine ⟨fun _ hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hx), disjoint_compl_left,
    fun _ => retained_nonneg _ _ _, fun _ => retained_le _ _ _, fun _ _ => by simp, ?_⟩
  intro f hf
  refine ite_eq_left (mem_internal.mpr ?_)
  obtain ⟨hx,hy⟩ := mem_internal.mp f.property
  simp only [Finset.mem_compl,mem_region,start,stop] at hf
  rcases hf with hu | hv
  · exact middle ht hL hx hu ((norm_sub_rev _ _).trans (Single.step _))
  · exact (middle ht hL hy hv (Single.step _)).symm

theorem response (htw : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ {t L : ℕ} {A : Finset Site},
      1 ≤ t → 64 * t ≤ L → A ⊆ sites t L → ∀ Ω,
      Angle.UniformCross Ω A (ends Ω t L) C := by
  obtain ⟨C,hC,h⟩ := Door.uniform_separated htw 5 (by norm_num)
  refine ⟨2 * C,by positivity,?_⟩
  intro t L A ht hL hA Ω
  have h₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h₂ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hi : Angle.UniformCross Ω A (box (4 * t + 1)) C := by
    apply Angle.uniformCross_swap
    refine h t (by positivity) 0 _ _ ?_ ?_ Ω
    · intro x hx
      rw [sub_zero]
      have hm := Critical.mem_box_norm.mp hx
      push_cast at hm
      linarith only [hm,h₁]
    · intro x hx y hy
      have hm := Critical.mem_box_norm.mp hx
      have hn := not_le.mp (mt Critical.mem_box_norm.mpr (Finset.mem_sdiff.mp (hA hy)).2)
      push_cast at hm hn
      linarith only [hm,hn,h₁,norm_sub_rev x y,norm_sub_norm_le y x]
  have ho : Angle.UniformCross Ω A (outer Ω L) C := by
    refine h L (by linarith only [h₂] : (0 : ℝ) < L) 0 _ _ ?_ ?_ Ω
    · intro x hx
      rw [sub_zero]
      linarith only [h₂,Critical.mem_box_norm.mp (Finset.mem_sdiff.mp (hA hx)).1]
    · intro x hx y hy
      have hm := Critical.mem_box_norm.mp (Finset.mem_sdiff.mp (hA hx)).1
      have hn := not_le.mp (mt Critical.mem_box_norm.mpr (Finset.mem_sdiff.mp hy).2)
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hn
      linarith only [hm,hn,h₂,norm_sub_rev x y,norm_sub_norm_le y x]
  let U (e : Bool) := if e then outer Ω L else box (4 * t + 1)
  have hu (e) : U e ⊆ ends Ω t L := by
    cases e
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  have hall (x) (hx : x ∈ ends Ω t L) : ∃ e, x ∈ U e := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ⟨false,hx⟩
    · exact ⟨true,hx⟩
  have hh (e) : Angle.UniformCross Ω A (U e) C := by
    cases e
    · exact hi
    · exact ho
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using Angle.uniformCross_cover U hu hall hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Uncolored
end
