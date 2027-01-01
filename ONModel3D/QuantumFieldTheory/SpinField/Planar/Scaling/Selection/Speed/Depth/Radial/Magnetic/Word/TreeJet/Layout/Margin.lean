module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Chart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison tests between the discrete boxes and the prescribed
positions in the original drawing. -/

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

theorem fine (h : Room m (j^N) (span R t j i k)) :
    64 * (Signal.step F j).val ≤ R.val * scale F.ratio.val (scene t) i k := by
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left
    (show (64:ℝ) ≤ span R t j i k by exact_mod_cast h.minimum)
    (Signal.step F j).property.le).trans (span_le ..)

theorem inside (h : Room m (j^N) (span R t j i k))
    (hx : dist (chart t j x) ((scene t).2 i).1 ≤
      3/32 * (R.val * scale F.ratio.val (scene t) i k)) : x ∈ core m N R t j i k := by
  refine h.within ?_
  apply (mul_le_mul_iff_right₀ (Signal.step F j).property).mp
  rw [← chart_dist t j]
  have he := dist_triangle (chart t j x) ((scene t).2 i).1 (chart t j (pin t j i))
  rw [dist_comm ((scene t).2 i).1] at he
  refine he.trans ((add_le_add hx (pin_error t j i)).trans ?_)
  rw [← mul_div_assoc]
  have hs := le_span R t j i k
  rw [mul_add,mul_one] at hs
  linarith only [fine h,hs,show 0 < (Signal.step F j).val from (Signal.step F j).property]

theorem covered (h : Room m (j^N) (span R t j i k)) (hx : x ∈ cover m N R t j i k) :
    dist (chart t j x) ((scene t).2 i).1 ≤ R.val * scale F.ratio.val (scene t) i k := by
  refine (dist_triangle _ (chart t j (pin t j i)) _).trans ?_
  rw [chart_dist]
  have he := mul_le_mul_of_nonneg_left (h.limit hx) (Signal.step F j).property.le
  refine (add_le_add he (pin_error t j i)).trans ?_
  rw [← mul_div_assoc]
  linarith only [fine h,span_le R t j i k,show 0 < (Signal.step F j).val from (Signal.step F j).property]

theorem successor (h : Room m (j^N) (span R t j i k))
    (h' : Room m (j^N) (span R t j i (k+1))) (hB : 16 ≤ F.ratio.val) :
    cover m N R t j i k ⊆ core m N R t j i (k+1) := by
  intro x hx
  refine inside h' ((covered h hx).trans ?_)
  have hp := mul_pos R.property (Magnetic.Word.Geometry.scale_pos F.ratio.property (scene t) i k)
  rw [scale,scale,pow_succ]
  exact (le_mul_of_one_le_right hp.le
    (show 1 ≤ 3/32 * F.ratio.val by linarith only [hB])).trans_eq (by unfold scale; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
