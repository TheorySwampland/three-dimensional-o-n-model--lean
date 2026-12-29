module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Pass
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Tile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen.Free
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A noisy screen around an arbitrary bounded set

Small cubes cover the outer boundary of a thick neighbourhood of the set.
The common panel on their doubles stays away from the set and separates it
from every record outside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi boxSum)
open UniqueCFT.Entropy (cmi)
open Window.Ramp (Panel Table truth sites)
open Window.Ramp.White (table)
open Recovery.Block (Cover.select Screen.region Screen.Separates Screen.free)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem screen (hν : IsFreeBoundaryState betaChi ν) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ t : ℕ in atTop, ∀ R : Finset Site, (∀ x ∈ R, ‖x‖ ≤ K*t) →
      ∃ Y : Panel, (∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 L) ∧
        (∀ x ∈ Y.support, ∃ y ∈ R, ‖x - y‖ ≤ 12*t) ∧
        (∀ x ∈ Y.support, ∀ y ∈ R, 4*t ≤ ‖x - y‖) ∧
        ∀ Q : Finset Site, (∀ x ∈ R, ∀ y ∈ Q, 10*t ≤ ‖x - y‖) →
          cmi (table hν (boxSum ν t)).H (truth R) Y.read (truth Q) ≤ ε := by
  obtain ⟨L,hL,h⟩ := Screen.free hν (Recovery.Block.Cover.count (K+7) 1) ε hε
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with t ht h₁
  intro R hR
  have h₁' : (1:ℝ) ≤ t := by exact_mod_cast h₁
  let D := thick ((K+10)*t) R (8*t)
  let A : Finset Site := (box ((K+12)*t)).filter fun z =>
    (∃ y ∈ R, ‖z - y‖ ≤ 12*t) ∧ ∀ y ∈ R, 4*t ≤ ‖z - y‖
  have wall {x : Site} (hx : x ∈ neighborhood D \ D) :
      (∃ y ∈ R, ‖x - y‖ ≤ 9*t) ∧ ∀ y ∈ R, 8*t < ‖x - y‖ := by
    obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨z,hz,hd⟩ := Recovery.Block.Compact.Cut.near hx
    obtain ⟨_,y,hy,hyz⟩ := mem_thick.mp hz
    rw [dist_eq_norm] at hd
    have h₂ : ‖x - y‖ ≤ 9*t := by
      linarith only [norm_sub_le_norm_sub_add_norm_sub x z y,hd,hyz,h₁']
    refine ⟨⟨y,hy,h₂⟩,fun y' hy' => ?_⟩
    by_contra! hh
    refine hn (mem_thick.mpr ⟨mem_box.mpr ?_,y',hy',hh⟩)
    push_cast
    linarith only [hR y hy,h₂,norm_sub_norm_le x y,h₁']
  have hs : neighborhood D \ D ⊆ move 0 (box ((K+7+2)*t)) := fun x hx => by
    obtain ⟨⟨y,hy,hd⟩,_⟩ := wall hx
    refine mem_cube.mpr ?_
    rw [sub_zero]
    push_cast
    linarith only [hR y hy,hd,norm_sub_norm_le x y]
  have hA : ∀ x ∈ neighborhood D \ D, move x (box (3*t)) ⊆ A := fun x hx z hz => by
    obtain ⟨⟨y,hy,hd⟩,hf⟩ := wall hx
    have h₂ := mem_cube.mp hz
    push_cast at h₂
    have h₃ : ‖z - y‖ ≤ 12*t := by
      linarith only [norm_sub_le_norm_sub_add_norm_sub z x y,h₂,hd]
    refine Finset.mem_filter.mpr ⟨mem_box.mpr ?_,⟨y,hy,h₃⟩,fun y' hy' => ?_⟩
    · push_cast
      linarith only [hR y hy,h₃,norm_sub_norm_le z y]
    have h₄ := norm_sub_le_norm_sub_add_norm_sub x z y'
    rw [norm_sub_rev x z] at h₄
    linarith only [h₄,hf y' hy',h₂,h₁']
  obtain ⟨T,h₂,h₃,h₄,h₅⟩ := Cover.select hs (show t ≤ 1*t by omega) hA
  obtain ⟨Y,hY,hc⟩ := ht T h₂ h₅
  have hy : Y.support ⊆ A := hY.1.trans (Finset.biUnion_subset.mpr h₄)
  refine ⟨Y,hY.2,fun x hx => (Finset.mem_filter.mp (hy hx)).2.1,
    fun x hx => (Finset.mem_filter.mp (hy hx)).2.2,fun Q hQ => hc Q R D ⟨h₃,?_,Or.inr ⟨?_,?_⟩⟩⟩
  · refine Finset.disjoint_left.mpr fun x hx hr => ?_
    have h₆ := (Finset.mem_filter.mp (Finset.biUnion_subset.mpr h₄ hx)).2.2 x hr
    rw [sub_self,norm_zero] at h₆
    linarith only [h₆,h₁']
  · refine thick_subset (by positivity) fun x hx => mem_box.mpr ?_
    push_cast
    linarith only [hR x hx,h₁']
  refine Finset.disjoint_left.mpr fun x hx hq => ?_
  obtain ⟨_,y,hy,hd⟩ := mem_thick.mp hx
  have h₆ := hQ y hy x hq
  rw [norm_sub_rev] at h₆
  linarith only [h₆,hd,h₁']

/-- A noisy panel reveals less than the spins on its support. -/
theorem coarse (T : Table ν) {P B D : Finset Window.Ramp.Label} {V : Finset Site}
    (hd : ∀ i ∈ sites D, i ∈ V) (h₁ : Disjoint P (truth V)) (h₂ : Disjoint P D) :
    cmi T.H P B D ≤ cmi T.H P B (truth V) := by
  have h := T.ssa.cmi_mono (B := B) (Finset.Subset.refl P)
    (Finset.subset_union_right : D ⊆ truth V ∪ D) (Finset.disjoint_union_right.mpr ⟨h₁,h₂⟩)
  rwa [UniqueCFT.Entropy.cmi_chain,T.private_channels P (fun i hi => Finset.mem_union_right _
    ((Window.Ramp.mem_truth _ _).mpr (hd i hi))),add_zero] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
