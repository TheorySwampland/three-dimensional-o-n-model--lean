module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Potential
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Soft

/-! # Affine recovery of a prescribed vector

Within one marked box all other atoms vanish. Three averages
preserve increments on the smaller concentric box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical QFTInfra.Foundation
open Selection.Observation.Estimate
open Discrete.Common
open Discrete.Cover (Layout box_le)
open Ward Ward.Stream
open Stress.Fixed.Construction
open Detector (point)
open Trace.Difference (Tensor)

variable {n m M r H : ℕ} {x : Fin n → Site} {a : Spacing}
    {y z : Site} {v : Point 2} {F : Tensor}

theorem tensor_eq (p : Layout m H M x) (v : Fin n → Point 2) {k : Fin n}
    (hy : y-x k ∈ box H) (i j : Fin 3) :
    tensor H x v i j y = v k i / 4 * ((y j:ℝ) - x k j) := by
  rw [tensor,Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · rw [atom,Contact.flux,Contact.cut_one (by omega : 0 < H+2)
      (box_le (Nat.le_add_right ..) hy),one_mul,Pi.sub_apply,Int.cast_sub]
  intro t _ ht
  have hn : y-x t ∉ box (2*(H+2)) := by
    intro hv
    have hu : dist (x t) (x k) ≤ (↑(2*(H+2):ℕ):ℝ) + H := by
      refine (dist_triangle (x t) y (x k)).trans (add_le_add ?_ ?_)
      · rw [dist_comm,dist_eq_norm]
        exact mem_box_norm.mp hv
      rw [dist_eq_norm]
      exact mem_box_norm.mp hy
    have hH : (8:ℝ) ≤ H := by exact_mod_cast p.wide
    push_cast at hu
    linarith only [p.apart t k ht,hu,hH]
  rw [atom,Contact.flux,Contact.cut_zero (by omega : 0 < H+2) hn,zero_mul,mul_zero]

theorem tensor_affine (p : Layout m H M x) (v : Fin n → Point 2) (k : Fin n) :
    Affine H (x k) (v k) (tensor H x v) := by
  have hz : x k-x k ∈ box H := by rw [sub_self]; exact Displacement.origin_mem _
  intro i j y hy
  rw [tensor_eq p v hy,tensor_eq p v hz,sub_self,mul_zero,zero_add]

theorem Affine.soft (hf : Affine H z v F) (hm : 2*m ≤ H) (hr : 3*r ≤ m) :
    Affine (H/2) z v (Stream.soft r F) := by
  intro i j y hy
  apply sub_eq_iff_eq_add'.mp
  refine triple_difference hr fun w hw => ?_
  have ha : y+w-z ∈ box H := by
    rw [show y+w-z = y-z+w by abel]
    exact box_le (by omega : H/2 + m ≤ H) (Displacement.add_mem hy hw)
  have hb : z+w-z ∈ box H := by rw [add_sub_cancel_left]; exact box_le (by omega) hw
  rw [hf i j _ ha,hf i j _ hb]
  simp only [Pi.add_apply,Int.cast_add]
  ring

def slope (v : Point 2) (i j k : Fin 3) :=
  if j = k then v i / 2 else 0

theorem Affine.physical_eq (hf : Affine H z v F) (a : Spacing) (i j : Fin 3) :
    ∃ b : ℝ, ∀ y, y-z ∈ box H →
      physical a F i j y = b + ∑ k, slope v i j k * point a y k := by
  refine ⟨physical a F i j z - v i / 2 * point a z j,fun y hy => ?_⟩
  simp only [slope,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [physical,physical,hf i j y hy]
  simp only [point]
  ring

theorem slope_curl (v : Point 2) (i : Fin 3) :
    ∑ j, (slope v i j j - slope v j i j) = v i := by
  simp [slope,Finset.sum_sub_distrib]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
