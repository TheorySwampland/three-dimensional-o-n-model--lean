module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Color.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith

/-! A fixed residue partition separates fine sites uniformly
in the coarse width. Closed half-cells lose at most one unit of the
center separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)

abbrev Color (r : ℕ) := Fin 3 → Fin r

namespace Color

variable {r : ℕ}

def paint (hr : 0 < r) (i : Site) : Color r := fun k =>
  ⟨(i k % (r:ℤ)).toNat,by
    have hh := Int.emod_lt_of_pos (i k) (Int.natCast_pos.mpr hr)
    omega⟩

theorem card (r : ℕ) : Fintype.card (Color r) = r^3 := by
  simp only [Color,Fintype.card_fun,Fintype.card_fin]

variable {hr : 0 < r} {i j : Site}

theorem distance (hv : paint hr i = paint hr j) (hij : i ≠ j) : (r:ℝ) ≤ ‖i-j‖ := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hij
  have he : i k % (r:ℤ) = j k % (r:ℤ) := by
    have ht : (i k % (r:ℤ)).toNat = (j k % (r:ℤ)).toNat := congrArg Fin.val (congrFun hv k)
    have h₁ := Int.emod_nonneg (i k) (Int.natCast_ne_zero.mpr hr.ne')
    have h₂ := Int.emod_nonneg (j k) (Int.natCast_ne_zero.mpr hr.ne')
    omega
  have hd : (r:ℤ) ∣ i k - j k := Int.ModEq.dvd (Int.ModEq.symm he)
  have hl : (r:ℤ) ≤ |i k - j k| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hk)) ((dvd_abs _ _).mpr hd)
  rw [← dist_eq_norm]
  refine le_trans ?_ (dist_le_pi_dist i j k)
  rw [Int.dist_eq]
  exact_mod_cast hl

theorem gap (hv : paint hr i = paint hr j) (hij : i ≠ j) {x y : Point 2}
    (hx : ‖x - embed i‖ ≤ 1/2) (hy : ‖y - embed j‖ ≤ 1/2) :
    (r:ℝ) - 1 ≤ ‖x-y‖ := by
  have hd := distance hv hij
  have he : embed (i-j) = embed i - embed j := by
    funext k
    exact Int.cast_sub _ _
  rw [← embed_norm,he,← dist_eq_norm] at hd
  rw [← dist_eq_norm,dist_comm] at hx
  rw [← dist_eq_norm] at hy
  rw [← dist_eq_norm]
  linarith only [hd,hx,hy,dist_triangle (embed i) x (embed j),dist_triangle x y (embed j)]

variable {I E : Type} {s : Finset I} {u : I → Site} {c : Color r}

def fiber (hr : 0 < r) (u : I → Site) (s : Finset I) (c : Color r) :=
  s.filter fun i => paint hr (u i) = c

theorem sum [AddCommMonoid E] (hr : 0 < r) (u : I → Site) (s : Finset I) (x : I → E) :
    ∑ c : Color r, ∑ i ∈ fiber hr u s c, x i = ∑ i ∈ s, x i :=
  Finset.sum_fiberwise s (fun i => paint hr (u i)) x

theorem separated (hu : Function.Injective u) {i j : I}
    (hi : i ∈ fiber hr u s c) (hj : j ∈ fiber hr u s c) (hij : i ≠ j) :
    (r:ℝ) ≤ ‖u i - u j‖ :=
  distance ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) (hu.ne hij)

end Color

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
