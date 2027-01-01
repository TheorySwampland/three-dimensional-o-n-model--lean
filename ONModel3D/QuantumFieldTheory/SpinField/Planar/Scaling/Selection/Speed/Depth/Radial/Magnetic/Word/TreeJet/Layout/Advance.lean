module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Margin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After recentering the shared report chart, the entire next ring is
strictly outside the preceding physical prediction wall. -/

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

open Recovery.Layer.Band.Tree (combine_assoc)
open Real

theorem wall_le (hf : Tree.Fits R T F.protect B (scene t))
    (hF : F.ratio.val = (B:ℝ)) (i : Chain (Contact.form t)) (k : ℕ) :
    (spacing T).val * Cut.Lattice.wall R T B (scene t) i k ≤
      R.val * scale F.ratio.val (scene t) i k := by
  have he := Tree.entry_le hf.pos R T (scene t) (.inr i)
  change (spacing T).val * Tree.entry R T B (scene t) (.inr i) ≤
    R.val * (((scene t).2 i).2.val * (B:ℝ)^0) at he
  rw [pow_zero,mul_one] at he
  rw [Cut.Lattice.wall,Nat.cast_mul,Nat.cast_pow,scale,← hF]
  rw [mul_left_comm (spacing T).val]
  exact (mul_le_mul_of_nonneg_left he (pow_nonneg F.ratio.property.le k)).trans_eq (by ring)

theorem next_scale (hf : Tree.Fits R T F.protect B (scene t))
    (hF : F.ratio.val = (B:ℝ)) (ha : (spacing T).val * width L = (Signal.step F j).val)
    (i : Chain (Contact.form t)) (k : ℕ) :
    32 * (Cut.Lattice.wall R T B (scene t) i k:ℝ) ≤
      width L * (span R t j i (k+1) + 1:ℝ) := by
  have hB : 32 ≤ F.ratio.val := by
    rw [hF]
    nlinarith only [hf.clearance,hf.finer]
  have h₁ := mul_le_mul hB (wall_le hf hF i k)
    (mul_nonneg (spacing T).property.le (Nat.cast_nonneg _)) F.ratio.property.le
  apply (mul_le_mul_iff_right₀ (spacing T).property).mp
  rw [← mul_assoc (spacing T).val (width L:ℝ),ha,mul_left_comm _ 32]
  refine (h₁.trans_eq ?_).trans (le_span R t j i (k+1)).le
  rw [scale,scale,pow_succ]
  ring

theorem raw_core {y : Site} {r : ℕ} (h : Room m j d)
    (hy : dist (center 0 L p) y ≤ 4*(width L:ℝ))
    (hr : 32 * (r:ℝ) ≤ width L * (d+1:ℝ)) (hx : x-y ∈ box r) :
    x ∈ region 0 L (inner m j d p) := by
  let c := center 0 L (Block.index 0 L x)
  have hc : dist x c ≤ (L:ℝ) := Block.tile_dist (Block.index_mem ..)
  have ht := mem_box_norm.mp hx
  rw [← dist_eq_norm] at ht
  have hd := mul_le_mul_of_nonneg_left
    (show (64:ℝ) ≤ d by exact_mod_cast h.minimum) (Nat.cast_nonneg (α := ℝ) (width L))
  have hw : (L:ℝ) ≤ width L := Nat.cast_le.mpr (by unfold width; omega)
  apply Block.mem_region.mpr
  apply h.within
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (Block.width_pos L) : 0 < (width L:ℝ))).mp
  rw [← Block.center_dist 0 L,← mul_div_assoc]
  linarith only [hc,ht,hd,hw,hr,hy,dist_comm x c,dist_comm (center 0 L p) y,
    dist_triangle c x y,dist_triangle c y (center 0 L p),Nat.cast_nonneg (α := ℝ) L]

theorem advance_support (hf : Tree.Fits R T F.protect B (scene t))
    (hF : F.ratio.val = (B:ℝ)) (ha : (spacing T).val * width L = (Signal.step F j).val)
    (h : Room m (j^N) (span R t j i (k+1))) (hc : Meet.Mixing.Interior K)
    (hx : x ∈ region 0 L (shell K N R t j i (k+1))) :
    x - physical T B t i ∉ box (Cut.Lattice.wall R T B (scene t) i k) := by
  intro he
  have hi := raw_core h (pin_distance hF ha i) (next_scale hf hF ha i k) he
  exact (sides hc (Block.mem_region.mp hx)).2 (Block.mem_region.mp hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
