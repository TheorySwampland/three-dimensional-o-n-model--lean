module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Frame
import Mathlib.Tactic.Positivity

/-! The two compact ranges on either side of the unit sphere
stay disjoint. They bound all cross-pair gaps and both mass factors. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer

open scoped Topology Pointwise
variable {n m : ℕ} {M L K α Δ : ℝ}

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace Track

theorem surfaces (A : Track α X) (B : Track α Y) :
    ∃ S T : Set (Point 2), IsCompact S ∧ IsCompact T ∧
      (∀ x i, inversion (A.z x i) ∈ S) ∧ (∀ y i, B.z y i ∈ T) ∧
      ∀ w ∈ S, ∀ z ∈ T, w ≠ z := by
  obtain ⟨U,hU,hu,ha⟩ := A.range
  obtain ⟨T,hT,ht,hb⟩ := B.range
  have hi : ContinuousOn inversion U :=
    fun x hx => (inv_continuousAt (hu x hx).1).continuousWithinAt
  refine ⟨_,_,hU.image_of_continuousOn hi,hT,
    fun x i => Set.mem_image_of_mem _ (ha x i),hb,?_⟩
  rintro _ ⟨x,hx,rfl⟩ y hy he
  obtain ⟨hn,hr⟩ := hu x hx
  have hl : 1 < radius (inversion x) := by
    rw [inv_radius hn]
    exact (one_lt_inv₀ (radius_pos hn)).mpr hr
  rw [he] at hl
  exact (ht y hy).2.not_ge hl.le

theorem cross (A : Track α X) (B : Track α Y) :
    ∃ C : ℝ, ∀ x y i j, gap α (inversion (A.z x i)) (B.z y j) ≤ C := by
  obtain ⟨S,T,hS,hT,ha,hb,hd⟩ := A.surfaces B
  have hm : ContinuousOn (fun p : Point 2 => 1 + radius p ^ (-α)) (S - T) := by
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_sub.mp hp
    have hu := radius_pos (sub_ne_zero.mpr (hd x hx y hy))
    exact (continuousAt_const.add (continuous_radius.continuousAt.rpow_const
      (Or.inl hu.ne'))).continuousWithinAt
  have hc : IsCompact (S - T) := by
    change IsCompact (Set.image2 (· - ·) S T)
    rw [← Set.image_prod]
    exact (hS.prod hT).image (continuous_fst.sub continuous_snd)
  obtain ⟨C,hC⟩ := hc.bddAbove_image hm
  refine ⟨C,?_⟩
  intro x y i j
  exact hC (Set.mem_image_of_mem _ (Set.sub_mem_sub (ha x i) (hb y j)))

theorem masses (A : Track α X) (B : Track α Y) (hΔ : 0 < Δ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x y i,
      mass Δ (Fin.append (inversion ∘ A.z x) (B.z y) i) ≤ L := by
  obtain ⟨S,T,hS,hT,ha,hb,_⟩ := A.surfaces B
  have hm : Continuous (mass Δ) :=
    continuous_radius.rpow_const (fun _ => Or.inr hΔ.le)
  obtain ⟨C,hC⟩ := (hS.union hT).bddAbove_image hm.continuousOn
  refine ⟨max 1 C,le_max_left ..,fun x y i =>
    (hC (Set.mem_image_of_mem _ ?_)).trans (le_max_right ..)⟩
  cases i using Fin.addCases with
  | left j => rw [Fin.append_left]; exact Or.inl (ha x j)
  | right j => rw [Fin.append_right]; exact Or.inr (hb y j)

end Track

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
