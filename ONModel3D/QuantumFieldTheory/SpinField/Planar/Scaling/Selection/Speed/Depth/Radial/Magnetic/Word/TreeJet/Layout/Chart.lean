module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Mark
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All stopped surveys use this same translated chart. -/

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

def chart (t : F.Tone) (j : ℕ) (x : Site) :=
  position (Signal.step F j) x + Signal.shift F.ratio.val (scene t)

theorem position_dist (a : Spacing) (x y : Site) :
    dist (position a x) (position a y) = a.val * ‖x-y‖ := by
  have he : position a x - position a y = position a (x-y) := by
    funext u
    simp only [position,Pi.sub_apply,Int.cast_sub,mul_sub]
  rw [dist_eq_norm,he]
  refine le_antisymm ?_ (Target.norm_site _ _)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg a.property.le (norm_nonneg _))).mpr fun u => ?_
  change ‖a.val * (((x-y) u):ℝ)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg a.property.le]
  refine mul_le_mul_of_nonneg_left ?_ a.property.le
  simpa only [Int.norm_eq_abs,Real.norm_eq_abs] using norm_le_pi_norm (x-y) u

theorem chart_dist (t : F.Tone) (j : ℕ) (x y : Site) :
    dist (chart t j x) (chart t j y) = (Signal.step F j).val * ‖x-y‖ := by
  rw [chart,chart,dist_add_right,position_dist]

theorem chart_error (t : F.Tone) (j : ℕ) (y : Point 2) :
    dist (chart t j (Collision.cell (Signal.step F j) (y - Signal.shift F.ratio.val (scene t)))) y ≤
      (Signal.step F j).val := by
  rw [chart,dist_eq_norm,show ∀ a b c : Point 2, a+b-c = a-(c-b) from fun a b c => by abel,
    ← dist_eq_norm]
  exact Collision.rounded_dist _ _

theorem pin_error (t : F.Tone) (j : ℕ) (i : Chain (Contact.form t)) :
    dist (chart t j (pin t j i)) ((scene t).2 i).1 ≤ (Signal.step F j).val :=
  chart_error t j _

def core (m N : ℕ) (R : Spacing) (t : F.Tone) (j : ℕ) (i : Chain (Contact.form t)) (k : ℕ) :=
  inner m (j^N) (span R t j i k) (pin t j i)

def cover (m N : ℕ) (R : Spacing) (t : F.Tone) (j : ℕ) (i : Chain (Contact.form t)) (k : ℕ) :=
  outer m (j^N) (span R t j i k) (pin t j i)

def shell (K : Channel (width m) A) (N : ℕ) (R : Spacing) (t : F.Tone) (j : ℕ)
    (i : Chain (Contact.form t)) (k : ℕ) :=
  inputs K (j^N) (span R t j i k) (pin t j i)

theorem sides (hc : Meet.Mixing.Interior K) (hx : x ∈ shell K N R t j i k) :
    x ∈ cover m N R t j i k ∧ x ∉ core m N R t j i k := inputs_sides hc hx

theorem nested : core m N R t j i k ⊆ cover m N R t j i k := by
  intro x hx
  unfold core inner at hx
  unfold cover outer
  rw [Block.mem_move_box] at hx ⊢
  exact hx.trans (Nat.cast_le.mpr (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.div_le_self ..)) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
