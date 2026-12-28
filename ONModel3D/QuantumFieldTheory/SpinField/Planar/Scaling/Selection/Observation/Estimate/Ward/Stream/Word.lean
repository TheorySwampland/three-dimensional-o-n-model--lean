module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Rigid

/-! # Affine matrix potentials at every marked lattice site -/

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

def word (a : Spacing) (H : ℕ) (x : Fin n → Site) : Difference.Tensor :=
  fun i j y => ∑ k, potential a H (x k) i j y

def soft (r : ℕ) (F : Difference.Tensor) : Difference.Tensor :=
  fun i j => triple r (F i j)

theorem word_curl (a : Spacing) (h : ℝ) (r : ℕ) (x : Fin n → Site) :
    curl (soft r (word a (wordRadius a h) x)) = Blur.wordField a h r x := by
  funext i y
  have he : curl (word a (wordRadius a h) x) i = flow a (wordRadius a h) x i :=
    funext fun y => curl_sum (fun k => potential a (wordRadius a h) (x k)) i y
  exact (congrFun (triple_curl r (word a (wordRadius a h) x) i).symm y).trans
    (congrArg (fun F => triple r F y) he)

/-- The slope is indexed by the prescribed displacement at the center. -/
def Affine (a : Spacing) (H : ℕ) (z : Site) (F : Difference.Tensor) : Prop :=
  ∀ i j y, y-z ∈ box H →
    F i j y = F i j z + a.val * (z i:ℝ) / 4 * ((y j:ℝ) - z j)

theorem potential_eq (a : Spacing) {k : Fin n} (hy : y-x k ∈ box H) (i j : Fin 3) :
    potential a H (x k) i j y = a.val * (x k i:ℝ) / 4 * ((y j:ℝ) - x k j) := by
  rw [potential,Contact.flux,Contact.cut_one (by omega : 0 < H+2)
    (box_le (Nat.le_add_right ..) hy),one_mul,Pi.sub_apply,Int.cast_sub]

theorem word_eq (a : Spacing) (p : Layout m H M x) {k : Fin n}
    (hy : y-x k ∈ box H) (i j : Fin 3) :
    word a H x i j y = a.val * (x k i:ℝ) / 4 * ((y j:ℝ) - x k j) := by
  rw [word,Finset.sum_eq_single_of_mem k (Finset.mem_univ k),potential_eq a hy]
  intro t _ ht
  have h₁ := p.apart t k ht
  have h : y-x t ∉ box (2*(H+2)) := by
    intro hv
    have hu : dist (x t) (x k) ≤ (↑(2*(H+2):ℕ):ℝ) + H := by
      refine (dist_triangle (x t) y (x k)).trans (add_le_add ?_ ?_)
      · rw [dist_comm,dist_eq_norm]
        exact mem_box_norm.mp hv
      rw [dist_eq_norm]
      exact mem_box_norm.mp hy
    have hH : (8:ℝ) ≤ H := by exact_mod_cast p.wide
    push_cast at hu
    linarith only [h₁,hu,hH]
  rw [potential,Contact.flux,Contact.cut_zero (by omega : 0 < H+2) h,zero_mul,mul_zero]

theorem word_affine (a : Spacing) (p : Layout m H M x) (k : Fin n) :
    Affine a H (x k) (word a H x) := by
  have hz : x k-x k ∈ box H := by rw [sub_self]; exact origin_mem _
  intro i j y hy
  rw [word_eq a p hy,word_eq a p hz,sub_self,mul_zero,zero_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream
end
