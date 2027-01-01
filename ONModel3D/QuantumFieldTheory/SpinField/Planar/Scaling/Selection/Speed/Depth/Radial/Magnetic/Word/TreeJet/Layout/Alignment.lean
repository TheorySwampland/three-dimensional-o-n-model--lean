module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Mark
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The radius in the prediction problem is obtained by advancing the
first integer wall, while the report uses the desired continuum size.
The first wall already resolves the entire chain accurately enough. -/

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
    {i : Chain (Contact.form t)} {k B : ℕ} {T : ℝ}

theorem pin_distance (hF : F.ratio.val = (B : ℝ))
    (ha : (spacing T).val * width L = (Signal.step F j).val)
    (i : Chain (Contact.form t)) :
    dist (center 0 L (pin t j i)) (physical T B t i) ≤ 4 * (width L : ℝ) := by
  let a := spacing T
  let b := Signal.step F j
  let v := ((scene t).2 i).1
  let w := Signal.shift B (scene t)
  let x := Tree.anchor T (scene t) (.inr i)
  let y := Target.origin T B (scene t)
  let u := position b (pin t j i)
  have hab : a.val ≤ b.val := (le_mul_of_one_le_right a.property.le
    (Nat.one_le_cast.mpr (Block.width_pos _))).trans_eq ha
  have hx : ‖position a x-v‖ ≤ b.val := by
    rw [← dist_eq_norm]
    exact (Collision.rounded_dist a v).trans hab
  have hy : ‖position a y-w‖ ≤ b.val := by
    rw [← dist_eq_norm]
    exact (Collision.rounded_dist a w).trans hab
  have hu : ‖v-w-u‖ ≤ b.val := by
    rw [norm_sub_rev,← dist_eq_norm]
    dsimp only [u,pin]
    rw [show Signal.shift F.ratio.val (scene t) = Signal.shift B (scene t) by rw [← hF]]
    exact Collision.rounded_dist b (v-w)
  rw [dist_comm,dist_eq_norm]
  apply le_of_mul_le_mul_left _ a.property
  refine (Target.norm_site a _).trans ?_
  rw [physical,Target.difference ha,mul_left_comm a.val,ha]
  have hv : ‖(position a x - position a y)-(v-w)‖ ≤
      ‖position a x-v‖ + ‖position a y-w‖ := by
    rw [show position a x - position a y - (v-w) = (position a x-v)-(position a y-w) by abel]
    exact norm_sub_le ..
  refine (norm_sub_le_norm_sub_add_norm_sub (position a x - position a y) (v-w) u).trans ?_
  linarith only [hx,hy,hu,hv,show 0 < b.val from b.property]

theorem alignment (hF : F.ratio.val = (B : ℝ))
    (ha : (spacing T).val * width L = (Signal.step F j).val)
    (hf : Tree.Fits R T F.protect B (scene t))
    (i : Chain (Contact.form t)) (k : ℕ) :
    Aligned L (span R t j i k) (Cut.Lattice.wall R T B (scene t) i k) (pin t j i)
      (physical T B t i) := by
  refine ⟨(pin_distance hF ha i).trans (mul_le_mul_of_nonneg_right
    (by norm_num : (4:ℝ) ≤ 10) (Nat.cast_nonneg _)),?_⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Cut.Lattice.wall,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_ofNat]
  apply (mul_le_mul_iff_right₀ (spacing T).property).mp
  have hu := span_le R t j i k
  rw [← ha,scale,congrArg (fun c : ℝ => c^k) hF] at hu
  have he := Tree.le_entry R T B (scene t) (.inr i)
  change R.val * (((scene t).2 i).2.val * (B:ℝ)^0) < _ at he
  rw [pow_zero,mul_one] at he
  have hn := mul_le_mul_of_nonneg_left
    (show (8:ℝ) ≤ Tree.entry R T B (scene t) (.inr i) by exact_mod_cast hf.large (.inr i))
    (spacing T).property.le
  have hp : 0 ≤ (B:ℝ)^k := by positivity
  linarith only [hu,mul_le_mul_of_nonneg_right he.le hp,mul_le_mul_of_nonneg_right hn hp,
    mul_nonneg (spacing T).property.le hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
