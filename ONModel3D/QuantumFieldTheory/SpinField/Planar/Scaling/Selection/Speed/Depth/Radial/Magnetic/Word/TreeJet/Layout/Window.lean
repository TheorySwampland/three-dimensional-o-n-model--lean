module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Aperture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every chain and every terminal annulus has a place in the same
finite set of bottom letters. The bound also covers their centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open Survey (thickness ring stop)
open scoped Classical

variable {A : Type} [Fintype A] {m j d L : ℕ} {K : Channel (width m) A} {p x : Site}

open Network
open Network.Diagram (Shape Data Chain Branch Node)
open Magnetic.Word.Geometry (scene loc unit scale Allowed)
open QFTInfra.Foundation (Point radius)
open Stress (position)
open Filter
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {t : F.Tone} {R : Spacing}
    {i : Chain (Contact.form t)} {k B N : ℕ} {T : ℝ}

open Network.Flow.Mark (Book)
variable {a : Signal.Mark} {g : ℕ} {ρ : Spacing} {b : Book κ}
    {u : Cut.Atom (Contact.form t)}

def smallBox (m j : ℕ) := (1+9*width m)*width m^j

theorem placed_le (hm : F.period = (width m:ℝ)) (hu : Allowed u) (j : ℕ) :
    ‖Collision.cell (Signal.step F j) (Signal.place F.ratio.val (scene t) u)‖ ≤ (smallBox m j:ℝ) := by
  refine (mem_box_norm.mp (Signal.bound (Signal.step F j) (Signal.place_le t u hu))).trans ?_
  apply Nat.cast_le.mpr
  apply Nat.ceil_le.mpr
  change ((F.period^j)⁻¹ + 9*F.period)/(F.period^j)⁻¹ ≤ _
  have hb := F.period_gt
  rw [hm] at hb ⊢
  unfold smallBox
  push_cast
  rw [div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (inv_le_one_of_one_le₀ (one_le_pow₀ hb.le)) le_rfl) (by positivity)

theorem point_le (hm : F.period = (width m:ℝ)) (hu : Allowed u) (j : ℕ) (b : Book κ) :
    ‖(point b t j u).1‖ ≤ (smallBox m j:ℝ) := by
  rw [point,Short.mark_eq _ _ _ _ hu]
  exact placed_le hm hu j

theorem pin_le (hm : F.period = (width m:ℝ)) (t : F.Tone) (j : ℕ)
    (i : Chain (Contact.form t)) : ‖pin t j i‖ ≤ (smallBox m j:ℝ) := by
  rw [pin_mark]
  have hu := zero_allowed (i := i) (t := t) (Nat.succ_pos _)
  exact placed_le hm hu j

namespace Fits

variable (h : Fits m N j d)
include h

theorem window (hp : ‖p‖ ≤ (smallBox m j:ℝ)) :
    outer m (j^N) d p ⊆ box (Survey.extentBox m j) := by
  intro y hy
  have hd := h.1.limit hy
  refine mem_box_norm.mpr ((norm_le_norm_sub_add y p).trans ((add_le_add hd hp).trans ?_))
  have hh : d + smallBox m j ≤ Survey.extentBox m j := by
    refine (Nat.add_le_add_right h.2.2 _).trans ?_
    rw [smallBox,Survey.extentBox,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  exact (add_le_add (half_le_self (Nat.cast_nonneg (α := ℝ) d)) le_rfl).trans
    (by exact_mod_cast hh)

theorem origin_le (hp : ‖p‖ ≤ (smallBox m j:ℝ)) :
    ‖origin m (j^N) d p‖ ≤ Survey.extentBox m j := by
  have hc : hub m (j^N) d p ∈ outer m (j^N) d p :=
    (Block.mem_move_box _ _ _).mpr (by rw [sub_self,norm_zero]; positivity)
  have hu := mem_box_norm.mp (h.window hp hc)
  let w := cell m (j^N) d
  have he := Block.center_dist 0 w (origin m (j^N) d p) 0
  rw [show center 0 w 0 = 0 by simp [center],dist_zero_right,sub_zero] at he
  exact (le_mul_of_one_le_left (norm_nonneg _)
    (Nat.one_le_cast.mpr (Block.width_pos w))).trans (he.ge.trans hu)

end Fits

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
