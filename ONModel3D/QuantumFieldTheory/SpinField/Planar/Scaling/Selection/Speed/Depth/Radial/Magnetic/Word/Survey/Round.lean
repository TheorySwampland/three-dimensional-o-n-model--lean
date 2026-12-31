module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! Pass the continuum separation margin to the snapped sites.
A fixed inverse aperture works simultaneously for all stencils,
with an onset that may depend on the stencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Critical Finset Meet Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Return.Local
open Letter.Period.Magnetic.Short (snap)
open Seed (Stencil)
open scoped Classical Topology
variable {A : Type} [Fintype A] {m g k L q : ℕ} {K : Channel (width m) A}
local notation "b" => (width m:ℝ)

open Smooth.Grid (point point_snap_tendsto)

theorem distance_le (j : ℕ) (x y : Site) :
    ‖point (width m) j x - point (width m) j y‖ ≤ ‖x-y‖ / b^j := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  simp only [Pi.sub_apply,point,← sub_div,norm_div,
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg (width m)) j)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he := norm_le_pi_norm (x-y) i
  simpa only [Pi.sub_apply,Int.norm_eq_abs,Real.norm_eq_abs,Int.cast_sub] using he

def Spaced (g : ℕ) (w : List Signal.Mark) :=
  ∀ i j : Index w, i ≠ j →
    4 * ((w.get i).2.1 + ((w.get j).2.1:ℝ)) < g * ‖(w.get i).1 - (w.get j).1‖

theorem spaced (hb : 1 < b) {ε : ℝ} (hg : 8 ≤ (g:ℝ)*ε) (D : Stencil q)
    (h : D.Separate ε) : ∀ᶠ j in atTop, Spaced g (D.order m j) := by
  have hg₀ : 0 < (g:ℝ) := by
    by_contra! hh
    rw [le_antisymm hh (Nat.cast_nonneg _),zero_mul] at hg
    norm_num at hg
  have hw : 1 < width m := by exact_mod_cast hb
  let t := fun j i => Smooth.sites (snap m j D.x) i
  have H : ∀ᶠ j in atTop, ∀ i l : Fin q, i ≠ l →
      4 * ((D.d i).val + (D.d l).val) <
        g * ‖point (width m) j (t j i) - point (width m) j (t j l)‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    by_cases hil : i = l
    · exact Eventually.of_forall fun _ he => (he hil).elim
    have hp := add_pos (D.d i).property (D.d l).property
    have H := mul_lt_mul_of_pos_left
      ((h i l hil).trans_le (Collision.Ring.radius_le_two_norm _)) hg₀
    have hi : 4 * ((D.d i).val + (D.d l).val) < g * ‖D.x i-D.x l‖ := by
      linarith only [H,mul_le_mul_of_nonneg_right hg hp.le]
    exact (((((point_snap_tendsto hw (D.x i)).sub
      (point_snap_tendsto hw (D.x l))).norm).const_mul (g:ℝ)).eventually
      (lt_mem_nhds hi)).mono fun _ hj _ => hj
  filter_upwards [H] with j hj i l hil
  have ht : (D.order m j).length = q := List.length_ofFn
  let I := Fin.cast ht i
  let J := Fin.cast ht l
  have h₀ := hj I J (fun he => hil (Fin.ext (congrArg (fun z : Fin q => z.val) he)))
  have he := h₀.trans_le (mul_le_mul_of_nonneg_left (distance_le (m := m) j (t j I) (t j J)) hg₀.le)
  rw [← mul_div_assoc,lt_div_iff₀ (pow_pos (zero_lt_one.trans hb) j)] at he
  have hget (u : Index (D.order m j)) :
      (D.order m j).get u =
        (t j (Fin.cast ht u),⌊b^j*(D.d (Fin.cast ht u)).val⌋₊,D.c (Fin.cast ht u)) :=
    List.get_ofFn (fun i : Fin q => (t j i,⌊b^j*(D.d i).val⌋₊,D.c i)) u
  rw [hget i,hget l]
  change 4 * ((⌊b^j*(D.d I).val⌋₊:ℝ) + (⌊b^j*(D.d J).val⌋₊:ℝ)) < g * ‖t j I - t j J‖
  refine lt_of_le_of_lt ?_ he
  have hb' := pow_nonneg (zero_lt_one.trans hb).le j
  have hI := Nat.floor_le (mul_nonneg hb' (D.d I).property.le)
  have hJ := Nat.floor_le (mul_nonneg hb' (D.d J).property.le)
  linarith only [hI,hJ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
