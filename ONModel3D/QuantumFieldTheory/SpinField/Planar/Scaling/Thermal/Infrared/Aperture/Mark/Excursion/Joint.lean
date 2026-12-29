module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Joint

/-! Restore two exterior arms after reading the middle excursion.
The time order is preserved on the actual finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Length.Arrival
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}
variable (τ : Band)
local notation "ν" => XY.freeState τ

open Current.Twist.Row.Aperture.Excursion (Good read leg_measurable complete)
open Current.Twist.Row.Aperture.Excursion renaming leg → branch
open Record.Contact (Annulus unit region window)

def atom {N : ℕ} (a x y b : ↥(box N)) (v u w : List ↥(box N)) : ℝ≥0∞ :=
  bare (Clock.graph τ N) a x v * bare (Clock.graph τ N) x y u * bare (Clock.graph τ N) y b w *
    integrate (v++u++w) (Z (Clock.graph τ N)) 1 / Z (Clock.graph τ N) 1

def entry (V : Annulus) (N j : ℕ) (t H : ℝ) (x y : Site) (e : Site × Site)
    (v u w : List ↥(box N)) : ℝ≥0∞ :=
  if h : x ∈ box N ∧ y ∈ box N ∧ e.1 ∈ box N ∧ e.2 ∈ box N then
    if Good V j t x y e ∧ (∃ z ∈ u, H ≤ dist z.val y) then
      atom τ ⟨e.1,h.2.2.1⟩ ⟨x,h.1⟩ ⟨y,h.2.1⟩ ⟨e.2,h.2.2.2⟩ v u w
    else 0
  else 0

def mass (V : Annulus) (N j : ℕ) (t H : ℝ) : ℝ≥0∞ :=
  ∑ x ∈ region V j, ∑ y ∈ region V j, ∑ e ∈ window j,
    ∑' v, ∑' u, ∑' w, ENNReal.ofReal (unit ν j) * entry τ V N j t H x y e v u w

theorem atom_bound {N : ℕ} (a x y b : ↥(box N)) (u : List ↥(box N)) :
    (∑' v, ∑' w, atom τ a x y b v u w) ≤
      Marked.read (Clock.graph τ N) 1 x y (fun r =>
        branch (Clock.graph τ N) x a r * branch (Clock.graph τ N) y b r) u := by
  let g := Clock.graph τ N
  let W := act (bare g y b) (Z g)
  have hW := measurable_act (bare g y b) (measurable_Z g)
  have hx (w : List ↥(box N)) : Measurable fun s =>
      bare g y b w * integrate w (Z g) s := (measurable_integrate _ (measurable_Z _)).const_mul _
  have hv (v : List ↥(box N)) : Measurable fun s =>
      bare g a x v * integrate v W s := (measurable_integrate _ hW).const_mul _
  apply (ENNReal.mul_le_mul_iff_right (Z_pos g 1).ne' (Z_top g 1)).mp
  rw [← bare_word g (F := fun r => branch g x a r * branch g y b r)
    ((leg_measurable g x a).mul (leg_measurable g y b))]
  refine le_trans ?_ (mul_le_mul_right
    (integrate_mono u zero_le_one le_rfl fun s hs _ => complete g hs a b x y) _)
  change Z g 1 * _ ≤ bare g x y u * integrate u (act (bare g a x) W) 1
  unfold act
  rw [integrate_sum u hv,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  refine le_of_eq (tsum_congr fun v => ?_)
  rw [integrate_smul u (measurable_integrate v hW),integrate_comm u v hW]
  unfold act
  rw [funext (integrate_sum u hx),integrate_sum v (fun w => measurable_integrate u (hx w))]
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [funext (integrate_smul u (measurable_integrate w (measurable_Z g)) (bare g y b w)),
    integrate_smul v (measurable_integrate u (measurable_integrate w (measurable_Z g))),
    atom,ENNReal.mul_div_cancel (Z_pos g 1).ne' (Z_top g 1),
    Signed.integrate_append,Signed.integrate_append]
  ac_rfl

theorem joint {N : ℕ} (a x y b : ↥(box N)) (A : ↥(box N) → Prop) :
    (∑' v, ∑' u, ∑' w, mark A u * atom τ a x y b v u w) ≤
      read (Clock.graph τ N) 1 x y A (fun r =>
        branch (Clock.graph τ N) x a r * branch (Clock.graph τ N) y b r) := by
  rw [tsum_comm]
  refine tsum_le_tsum fun u => ?_
  simp only [ENNReal.tsum_mul_left]
  exact mul_le_mul_right (atom_bound τ a x y b u) _
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion
end
