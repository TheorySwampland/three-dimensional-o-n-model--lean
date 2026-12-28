module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Trim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The omitted rows and all boxes needed to restore them stay in
the same private region. Their total number is bounded by the parent
volume at the nominal lattice scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale Budget.Geometry

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)
    {U S J : Finset Site} {i : ℕ} {c : Site}

theorem withdraw_card {ω : t.Ω U} {b : ↥(t.B U)}
    (hi : i < t.f) (hb : b ∈ t.selected ω) :
    ((t.withdraw (location t.r ω b) i).card : ℝ) ≤
      125 * ((t.r:ℝ) * N^(t.height i + step t.J))^3 := by
  have hm := card_le_card (t.withdraw_cover hi hb)
  rw [move,card_map,PhaseDiagram.Pressure.box_card] at hm
  have he := radius_pos t.resolution.inner t.size.one (Past.height_nonneg t (i+1))
  change 1 ≤ t.extent i at he
  have hx := pow_le_pow_left₀ (Nat.zero_le _) (show
    2*(2*t.extent i)+1 ≤ 5 * t.extent i by omega) 3
  have hr := radius_bound t.resolution.inner t.size.one (Past.height_nonneg t (i+1))
  rw [← Past.height_succ t]
  refine (Nat.cast_le.mpr (hm.trans hx)).trans ?_
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_pow]
  convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hr.2 3)
    (by norm_num : (0:ℝ) ≤ 5^3) using 1
  all_goals norm_num [extent]

theorem inset_card (o : Site) (i : ℕ) :
    (t.inset o i).card ≤ (t.extent i)^3 := by
  refine (card_le_card (t.inset_parent o i)).trans ?_
  rw [parent,NonGaussian.Encounter.cube_card]
  exact Nat.pow_le_pow_left (t.mesh_extent i) 3

variable (g : Gap c R S) {ω : t.Ω (t.U g J)} {b : ↥(t.B (t.U g J))}

theorem withdraw_room (hw : 1/g.width ≤ N^t.β) (hi : i < t.f) (hb : b ∈ t.selected ω) :
    halo (t.withdraw (location t.r ω b) i) (t.reopen i + 1) ⊆ t.W g J := by
  have h := radius_pos t.resolution.inner t.size.one (Past.height_nonneg t (i+1))
  change 1 ≤ t.extent i at h
  have hs := (t.reopen_outer i).trans (t.outer_extent i)
  have ht := t.extent_limit hi
  exact (halo_cube (t.withdraw_cover hi hb) (by omega : 2*t.extent i + (t.reopen i + 1) ≤ t.w)).trans
    (Geometry.support t.size.positive t.size.side_pos (t.size.width g.width_pos hw)
      t.size.block_fits ω b)

theorem withdraw_inside (hw : 1/g.width ≤ N^t.β) (hi : i < t.f) (hb : b ∈ t.selected ω) :
    t.withdraw (location t.r ω b) i ⊆ t.W g J :=
  (self_halo _ _).trans (t.withdraw_room g hw hi hb)


theorem reopen_cover (hw : 1/g.width ≤ N^t.β) (hi : i < t.f)
    (hb : b ∈ t.selected ω) {x : Site} (hx : x ∈ t.withdraw (location t.r ω b) i) :
    move x (box (t.reopen i + 1)) ⊆ t.W g J :=
  fun _ hy => t.withdraw_room g hw hi hb (mem_biUnion.mpr ⟨x,hx,hy⟩)

theorem clear_pins (J : Finset Site) : Disjoint J (t.W g J) := by
  have hw : 0 < (t.w:ℝ) := Nat.cast_pos.mpr
    ((Nat.mul_pos t.size.positive t.size.side_pos).trans_le t.size.block_fits)
  refine disjoint_left.mpr fun x hx hy => ?_
  have h : (t.w:ℝ) ≤ dist x x := (mem_filter.mp hy).2 _ (mem_union_left _ hx)
  rw [dist_self] at h
  exact hw.not_ge h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
