module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Offset
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Average overlap of the actual shifted trial windows. The set of
remaining blocks is arbitrary. Each eligible choice is counted by its
whole small cell, so small lattice radii cost no extra power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale

open Finset StatisticalMechanics Budget.Geometry
open NonGaussian.Encounter (cube cube_card)
open Trial.Relay (offset offset_subset offset_card offset_card_eq)

def windowMass (o : Site) (l : ℕ) (x : Site) :=
  if x ∈ offset o l then ((offset o l).card : ℝ)⁻¹ else 0

def blockMass (r k l : ℕ) {B : Finset Site} (b : ↥B) (x : Site) :=
  (∑ q ∈ choices k b, windowMass (corner r q) l x) / (choices k b).card

def averageMass (r k l : ℕ) {B : Finset Site} (S : Finset ↥B) (x : Site) :=
  (∑ b ∈ S, blockMass r k l b x) / (S.card:ℝ)

variable {r k l R : ℕ} {B : Finset Site} {N d β : ℝ}

theorem windowMass_nonneg (o : Site) (l : ℕ) (x : Site) : 0 ≤ windowMass o l x :=
  ite_nonneg (by positivity) le_rfl

theorem window_pack (hr : 0 < r) (hl : r ≤ l) (A : Finset Site) (x : Site) :
    (A.filter fun q => x ∈ offset (corner r q) l).card * r^3 ≤ 125 * l^3 := by
  let F (q : Site) := cube (corner r q) r
  let T := A.filter fun q => x ∈ offset (corner r q) l
  have hd : (T : Set Site).PairwiseDisjoint F := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj => h (((cell_iff hr).mpr hi).symm.trans
      ((cell_iff hr).mpr hj))
  have hu : T.biUnion F ⊆ move x (box (2*l)) := by
    intro y hy
    obtain ⟨q,hq,hq'⟩ := mem_biUnion.mp hy
    have he := cell_dist hr (((cell_iff hr).mpr hq').trans (cell_corner hr q).symm)
    have hw := Bridge.in_cube.mp (offset_subset _ _ (mem_filter.mp hq).2)
    rw [dist_comm] at hw
    refine Bridge.in_cube.mpr ((dist_triangle _ _ _).trans ((add_le_add he hw).trans ?_))
    exact_mod_cast (show r+l ≤ 2*l by omega)
  have ht := card_le_card hu
  rw [card_biUnion hd,move,card_map,PhaseDiagram.Pressure.box_card] at ht
  simp only [F,cube_card,sum_const,nsmul_eq_mul] at ht
  exact ht.trans ((Nat.pow_le_pow_left (by omega : 2*(2*l)+1 ≤ 5*l) 3).trans_eq
    (by rw [mul_pow]; rfl))

theorem window_sum (hr : 0 < r) (hl : r ≤ l) (A : Finset Site) (x : Site) :
    ∑ q ∈ A, windowMass (corner r q) l x ≤ 512000 / (r:ℝ)^3 := by
  have h₀ := offset_card x l
  rw [offset_card_eq] at h₀
  have h₁ := (window_pack hr hl A x).trans (Nat.mul_le_mul_left 125 h₀)
  rw [← mul_assoc] at h₁
  simp only [windowMass,offset_card_eq,← sum_filter,sum_const,nsmul_eq_mul,← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h₁

theorem block_sum (hr : 0 < r) (hk : 0 < k) (hl : r ≤ l) (S : Finset ↥B) (x : Site) :
    ∑ b ∈ S, blockMass r k l b x ≤ 512000 / (r:ℝ)^3 / (k:ℝ)^3 := by
  have hd : (S : Set ↥B).PairwiseDisjoint (choices k) := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj => h (Subtype.ext
      (((cell_iff hk).mpr hi).symm.trans ((cell_iff hk).mpr hj)))
  have h := window_sum hr hl (S.biUnion (choices k)) x
  rw [sum_biUnion hd] at h
  simp only [blockMass,choices,cube_card,Nat.cast_pow,← sum_div]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem coverage (a : Size R r N d β) (hl : r ≤ l) (S : Finset ↥B) (x : Site) :
    averageMass r (side N d) l S x ≤ 512000 * N^d / ((S.card:ℝ) * R^3) := by
  have hs := a.side_cube.1
  have hR := a.exact_radius
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr a.positive
  have hn := a.base
  rw [averageMass,mul_comm (S.card:ℝ),← div_div]
  refine div_le_div_of_nonneg_right ((block_sum a.positive a.side_pos hl S x).trans ?_)
    (Nat.cast_nonneg _)
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hs).trans_eq ?_
  rw [hR,Real.rpow_sub hn,Real.rpow_ofNat]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale
end
