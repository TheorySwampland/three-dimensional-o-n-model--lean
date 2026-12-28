module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Graph
import Mathlib.Tactic

/-! Two periodic layers at half the time period, and the separation of all incident neighbors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

abbrev Surface (b d : ℕ+) := ZMod b.val × ZMod d.val

def plane (b d : ℕ+) (t : ZMod L.val) : Finset (Torus L b d) :=
  Finset.univ.map ⟨fun z : Surface b d => (t,z), fun _ _ hz => congrArg Prod.snd hz⟩

theorem plane_mem {x : Torus L b d} {t : ZMod L.val} :
    x ∈ plane b d t ↔ x.1 = t := by
  rw [plane, Finset.mem_map]
  constructor
  · rintro ⟨z, -, rfl⟩
    rfl
  intro hx
  exact ⟨x.2, Finset.mem_univ _, Prod.ext hx.symm rfl⟩

theorem plane_card (b d : ℕ+) (t : ZMod L.val) :
    (plane b d t).card = b.val * d.val := by
  simp [plane, Surface, ZMod.card]

def antipode (L : ℕ+) : ZMod L.val := ((L.val/2 : ℕ) : ZMod L.val)

def dist (x y : ZMod L.val) := (y-x).valMinAbs.natAbs

theorem dist_triangle (x y z : ZMod L.val) : dist x z ≤ dist x y + dist y z := by
  have h := (ZMod.natAbs_valMinAbs_add_le (y-x) (z-y)).trans (Int.natAbs_add_le _ _)
  rwa [add_comm (y-x) (z-y), sub_add_sub_cancel] at h

theorem dist_opposite (L : ℕ+) : dist 0 (antipode L) = L.val/2 := by
  have hh := L.pos
  rw [dist, sub_zero, antipode, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega), min_eq_left (by omega)]

theorem near_time {x y : Torus L b d} (h : J β (box L b d) x y ≠ 0) : dist x.1 y.1 ≤ 1 := by
  have hu (i : Fin 3) : ((box L b d (Pi.single i 1)).1).valMinAbs.natAbs ≤ 1 := by
    by_cases hi : i = 0
    · rw [hi]
      have h₁ : (box L b d (Pi.single 0 1)).1 = 1 := by simp [box]
      rw [h₁, ZMod.valMinAbs_natAbs_eq_min]
      exact (min_le_left _ _).trans (by rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _)
    · have h₀ : (box L b d (Pi.single i 1)).1 = 0 := by
        simp [box, Pi.single_eq_of_ne (Ne.symm hi)]
      simp [h₀]
  obtain ⟨i, hi | hi⟩ := J_ne h
  · rw [dist, hi, Prod.fst_add, add_sub_cancel_left]
    exact hu i
  rw [dist, hi, Prod.fst_add, sub_add_cancel_left, ZMod.natAbs_valMinAbs_neg]
  exact hu i

variable {x y i j : Torus L b d}

theorem plane_disjoint (b d : ℕ+) (hL : 16 ≤ L.val) :
    Disjoint (plane b d (0 : ZMod L.val)) (plane b d (antipode L)) := by
  refine Finset.disjoint_left.mpr fun z hz hz' => ?_
  have he := (plane_mem.mp hz').symm.trans (plane_mem.mp hz)
  have hh := dist_opposite L
  simp only [he, dist, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero] at hh
  omega

theorem plane_none (hL : 16 ≤ L.val) (hx : x ∈ plane b d (0 : ZMod L.val))
    (hy : y ∈ plane b d (antipode L)) : J β (box L b d) x y = 0 := by
  by_contra hn
  have he := near_time hn
  rw [plane_mem.mp hx, plane_mem.mp hy, dist_opposite] at he
  omega

theorem neighbors_far (hL : 16 ≤ L.val) (hx : x ∈ plane b d (0 : ZMod L.val))
    (hy : y ∈ plane b d (antipode L))
    (hi : J β (box L b d) i x ≠ 0) (hj : J β (box L b d) j y ≠ 0) :
    L.val ≤ 3*(j-i).1.valMinAbs.natAbs := by
  have he := (dist_triangle x.1 i.1 y.1).trans (Nat.add_le_add_left (dist_triangle i.1 j.1 y.1) _)
  have h₁ := near_time (x := x) (y := i) (by rwa [J_symm] : J β (box L b d) x i ≠ 0)
  have h₂ := near_time hj
  have hh : dist x.1 y.1 = L.val/2 := by rw [plane_mem.mp hx, plane_mem.mp hy, dist_opposite]
  change L.val ≤ 3 * dist i.1 j.1
  omega

theorem neighbors_apart (hL : 16 ≤ L.val) (hx : x ∈ plane b d (0 : ZMod L.val))
    (hy : y ∈ plane b d (antipode L)) (i : Torus L b d) :
    J β (box L b d) i x = 0 ∨ J β (box L b d) i y = 0 := by
  by_contra! hn
  have he := neighbors_far hL hx hy hn.1 hn.2
  simp at he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
