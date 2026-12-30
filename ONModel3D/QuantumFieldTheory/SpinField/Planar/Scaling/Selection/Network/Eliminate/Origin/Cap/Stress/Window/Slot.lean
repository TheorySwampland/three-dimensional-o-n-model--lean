module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each entry in a valid list occupies one distinct site. Under shell
motion the local packing radii still give room for separate probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open QFTInfra.Foundation
open Thermal.Exclusion.Delete.Exterior
open Thermal.Exclusion.Delete.Exterior.Shell (Slots Valid region fraction fraction_pos)
open Thermal.Exclusion.Delete.Exterior.Shell.Flow (Ready chart agreement inner_fixed)
open Packing (sites)

variable {u : Slots} {ρ t R : ℝ}

def point (u : Slots) (j : Fin u.length) := (u.get j).1

theorem sites_iff {E : Type} {ι : Type}
    (a : List (E × ι)) (v : E) : v ∈ sites a ↔ ∃ b ∈ a, Prod.fst b = v := by
  classical
  simp only [sites, List.mem_toFinset, List.mem_map]

theorem point_mem (u : Slots) (j : Fin u.length) : point u j ∈ sites u := by
  exact (sites_iff _ _).mpr ⟨u.get j,List.get_mem u j,rfl⟩

theorem point_injective (hu : Valid u) : Function.Injective (point u) := by
  induction u with
  | nil => exact fun i => nomatch i
  | cons a u ih =>
    rcases a with ⟨y,e⟩
    obtain ⟨hv,_,ha⟩ := (Shell.valid_cons e).mp hu
    have hn := ha.new fraction_pos
    intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        change y = point u j at h
        exact (hn (h.symm ▸ point_mem u j)).elim
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        change point u i = y at h
        exact (hn (h ▸ point_mem u i)).elim
      | succ j => exact congrArg Fin.succ (ih hv h)

def order (hu : Valid u) : Fin u.length ≃ ↥(sites u) := by
  refine Equiv.ofBijective (fun j => ⟨point u j,point_mem u j⟩) ⟨?_,?_⟩
  · exact fun i j h => point_injective hu (congrArg Subtype.val h)
  rintro ⟨v,hv⟩
  rw [sites_iff] at hv
  obtain ⟨a,ha,rfl⟩ := hv
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp ha
  exact ⟨j,Subtype.ext (congrArg Prod.fst hj)⟩

def centre (R : ℝ) (u : Slots) (ρ t : ℝ) (j : Fin u.length) : Point 2 :=
  R • chart ρ t (point u j)

def extent (R : ℝ) (u : Slots) (j : Fin u.length) : ℝ :=
  R * (Packing.radius (sites u) (point u j) / 64)

theorem extent_pos (hR : 0 < R) (j : Fin u.length) : 0 < extent R u j :=
  mul_pos hR (div_pos (Packing.radius_pos _ _) (by norm_num))

theorem extent_le (hR : 0 < R) (j : Fin u.length) : extent R u j ≤ R / 64 := by
  unfold extent Packing.radius
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hR.le (Packing.gap_le_one _ _)) (by norm_num)

theorem centre_norm (hR : 0 < R) (hr : Ready ρ t) (hu : Valid u) (j : Fin u.length) :
    48*R < ‖centre R u ρ t j‖ ∧ ‖centre R u ρ t j‖ < 85*R := by
  have hx := hu.2 _ (point_mem u j)
  have hd := hr.close.distortion (point u j) 0
  rw [inner_fixed (x := 0) (by simp), (agreement hx ρ t).self_of_nhds,
    dist_zero_right,dist_zero_right] at hd
  have hl : 48 < ‖chart ρ t (point u j)‖ := by linarith only [hx.1,hd.1]
  have hh : ‖chart ρ t (point u j)‖ < 85 := by linarith only [hx.2,hd.2]
  rw [centre,norm_smul,Real.norm_of_nonneg hR.le,mul_comm 48,mul_comm 85]
  exact ⟨mul_lt_mul_of_pos_left hl hR,mul_lt_mul_of_pos_left hh hR⟩

theorem centre_apart (hR : 0 < R) (hr : Ready ρ t) (hu : Valid u) (i j : Fin u.length)
    (h : i ≠ j) :
    10 * (extent R u i + extent R u j) < dist (centre R u ρ t i) (centre R u ρ t j) := by
  have hn := (point_injective hu).ne h
  have hi := Packing.radius_le (point_mem u j) hn.symm
  have hj := Packing.radius_le (point_mem u i) hn
  rw [dist_comm] at hj
  have hs := (hr.separated (hu.2 _ (point_mem u i)) (hu.2 _ (point_mem u j))).1
  have hd := dist_pos.mpr hn
  unfold centre extent
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hR.le,← dist_eq_norm,
    ← mul_add, mul_left_comm]
  exact mul_lt_mul_of_pos_left (by linarith only [hi,hj,hs,hd]) hR

theorem centre_far (hR : 0 < R) (hr : Ready ρ t) (hu : Valid u) (i : Fin u.length) :
    10 * (R + extent R u i) < ‖centre R u ρ t i‖ := by
  linarith only [(centre_norm hR hr hu i).1, extent_le hR i, hR]

theorem centre_inside (hR : 0 < R) (hr : Ready ρ t) (hu : Valid u) (i : Fin u.length) :
    ‖centre R u ρ t i‖ + 4 * extent R u i < 128 * R := by
  linarith only [(centre_norm hR hr hu i).2,extent_le hR i,hR]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
