module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector.Lattice

/-! # Physical normalization and affine reproduction through three averages -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (blur blur_sub)
open Discrete.Cover (Layout Plateau box_le wordRadius pairRadius Sizes)
open Construction.Displacement (origin_mem)
open Ward.Blur (triple triple_eq triple_sum triple_curl)

variable {n m M r H R : ℕ} {x : Fin n → Site} {a : Spacing} {h : ℝ}
    {y z : Site}

open QFTInfra.Foundation
open Detector (point)
open Equator.Trace.Source.Local (blur_const)

variable {F : Difference.Tensor}

theorem triple_add (r : ℕ) (f g : Site → ℝ) :
    triple r (fun y => f y + g y) = fun y => triple r f y + triple r g y := by
  simp only [triple,Source.Local.blur_add]

theorem blur_translate (r : ℕ) (f : Site → ℝ) (d : Site) :
    blur r (fun y => f (d+y)) = fun y => blur r f (d+y) := by
  funext y
  simp only [blur,add_assoc]

theorem triple_translate (r : ℕ) (f : Site → ℝ) (d : Site) :
    triple r (fun y => f (d+y)) = fun y => triple r f (d+y) := by
  simp only [triple,blur_translate]

theorem triple_difference {f : Site → ℝ} {c : ℝ} (hr : 3*r ≤ m)
    (hf : ∀ w ∈ box m, f (y+w) - f (z+w) = c) :
    triple r f y - triple r f z = c := by
  have he := triple_eq (y := (0:Site)) (f := fun w => f (y+w) - f (z+w)) hr
    (fun w hw => by rw [zero_add]; exact hf w hw)
  simpa only [triple,blur_sub,blur_translate,add_zero] using he

theorem Affine.soft (hf : Affine a H z F) (hm : 2*m ≤ H) (hr : 3*r ≤ m) :
    Affine a (H/2) z (soft r F) := by
  intro i j y hy
  apply sub_eq_iff_eq_add'.mp
  refine triple_difference hr fun w hw => ?_
  have ha : y+w-z ∈ box H := by
    rw [show y+w-z = y-z+w by abel]
    exact box_le (by omega : H/2 + m ≤ H) (Construction.Displacement.add_mem hy hw)
  have hb : z+w-z ∈ box H := by rw [add_sub_cancel_left]; exact box_le (by omega) hw
  rw [hf i j _ ha,hf i j _ hb]
  simp only [Pi.add_apply,Int.cast_add]
  ring

/-- A central lattice curl uses a two-cell difference. -/
def physical (a : Spacing) (F : Difference.Tensor) : Difference.Tensor :=
  fun i j y => 2 * a.val * F i j y

def slope (a : Spacing) (z : Site) (i j k : Fin 3) :=
  if j = k then point a z i / 2 else 0

theorem Affine.physical_eq (hf : Affine a H z F) (i j : Fin 3) :
    ∃ b : ℝ, ∀ y, y-z ∈ box H →
      physical a F i j y = b + ∑ k, slope a z i j k * point a y k := by
  refine ⟨physical a F i j z - point a z i / 2 * point a z j,fun y hy => ?_⟩
  simp only [slope,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [physical,physical,hf i j y hy]
  simp only [point]
  ring

theorem slope_curl (a : Spacing) (z : Site) (i : Fin 3) :
    ∑ j, (slope a z i j j - slope a z j i j) = point a z i := by
  simp [slope,Finset.sum_sub_distrib]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream
end
