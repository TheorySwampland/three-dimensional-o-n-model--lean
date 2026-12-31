module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Sparse
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Face
import Mathlib.Tactic

/-! Representatives chosen independently around neighboring sites
can be joined in the same large box. A good coordinate plane transverse
to a second axis meets both selected cube boundaries. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry

open Finset
open PhaseDiagram.Decay.Radial (rad rad_eq_zero rad_le_iff natAbs_le_rad rad_step)
open Sign (Route)

variable {H : ℕ} {x : Site → ℝ} {a : ℝ} {u : Site}

private theorem section_point (k : Fin 3) {m : ℕ} (hm : m < H) (x : Site → ℝ) :
    ∃ y ∈ shell (radius H x), y k = (m:ℤ) := by
  let n := radius H x
  have hn : m < n := hm.trans_le (mem_Icc.mp (radius_mem H x)).1
  let y : Site := fun j => if j = k then m else n
  refine ⟨y,(mem_shell (Nat.zero_lt_of_lt hn)).mpr ?_,by simp [y]⟩
  refine le_antisymm (rad_le_iff.mpr fun j => ?_) ?_
  · by_cases hj : j = k
    · simpa only [y,ite_eq_left hj,Int.natAbs_natCast] using hn.le
    simp [y,hj]
  obtain ⟨j,hj⟩ := exists_ne k
  simpa [y,hj] using natAbs_le_rad y j

theorem inside (hH : 0 < H) (hu : u ∈ shell (radius H x)) : u ∈ box (5*H) := by
  simpa only [zero_add] using shell_inside hH
    (show rad 0 ≤ 1 by rw [rad_eq_zero.mpr rfl]; decide) hu

theorem Sparse.reach (hb : Sparse H x a) (hH : 0 < H) (hu : u ∈ shell (radius H x)) :
    ∃ U ⊆ box (5*H), Route (fun v w => Adj v w ∧ a ≤ x v ∧ a ≤ x w) u (rep H x) U :=
  (Path.boundary (hH.trans_le (mem_Icc.mp (radius_mem H x)).1) hu (rep_mem hH)).route
    (fun _ hy => ⟨inside hH hy,hb.shell_good hH hy⟩)

theorem Sparse.neighbor (hb : Sparse H x a) (hH : 0 < H) (j : Fin 3) :
    ∃ U ⊆ box (5*H), Route (fun v w => Adj v w ∧ a ≤ x v ∧ a ≤ x w)
      (rep H x) (Pi.single j 1 + rep H (fun u => x (Pi.single j 1+u))) U := by
  let z : Site := Pi.single j 1
  let y := fun u => x (z+u)
  let S := fun u => u ∈ box (5*H) ∧ a ≤ x u
  have hz : rad z ≤ 1 := (rad_step j).le
  obtain ⟨k,hk⟩ := exists_ne j
  obtain ⟨m,hm,hg⟩ := hb.plane k
  obtain ⟨b,hb',he⟩ := section_point k hm x
  obtain ⟨c,hc,hf⟩ := section_point k hm y
  have he' : (z+c) k = (m:ℤ) := by simp [z,hk,hf]
  have h₁ : Path S (rep H x) b := by
    have h := Path.boundary (hH.trans_le (mem_Icc.mp (radius_mem H x)).1) (rep_mem hH) hb'
    simpa only [zero_add] using h.shift (T := S) 0 (fun v hv => by
      rw [zero_add]
      exact ⟨inside hH hv,hb.shell_good hH hv⟩)
  have h₂ : Path S b (z+c) :=
    Path.face (inside hH hb') (shell_inside hH hz hc) (he.trans he'.symm)
      (fun v hv e => ⟨hv,hg v hv (e.trans he')⟩)
  have h₃ : Path S (z+c) (z+rep H y) :=
    (Path.boundary (hH.trans_le (mem_Icc.mp (radius_mem H y)).1) hc (rep_mem hH)).shift z
      (fun _ hv => ⟨shell_inside hH hz hv,hb.shift_good hH hz hv⟩)
  exact (h₁.trans (h₂.trans h₃)).route (fun _ h => h)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry
