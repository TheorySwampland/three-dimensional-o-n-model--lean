module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Coordinate

/-! Convert the two marked quantities to the same periodic kernel.
The endpoint carries one factor of the field, and the pairing carries two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open Filter High Stiffness Stiffness.Mark
open LeeYang (mean)
open scoped InnerProductSpace

variable {N L b d : ℕ+}
variable {J : Torus L b d → Torus L b d → ℝ} {H : Torus L b d → SpinSpace N} {E : Axes N}
    {A B S U : Finset (Torus L b d)} {i j : Torus L b d} {r t u C D X P M : ℝ}
variable {h β : ℝ} {k : Fin N}
open Direction (north)
open Stiffness.Slab (torusKernel)
open LayerBridge.Capacity (mean_const_mul)
open FixedCenter.Large.Window (mean_sum)

abbrev net (L b d : ℕ+) (β : ℝ) := High.J β (High.box L b d)

def weight (k : Fin N) (β h : ℝ) (z : Torus L b d) :=
  h * torusKernel 0 k β h (High.box L b d) z

theorem weight_nonneg (hk : k ≠ 0) (hβ : 0 ≤ β) (hh : 0 ≤ h) (z : Torus L b d) :
    0 ≤ weight k β h z := by
  have he := High.kernel_eq hk β h (High.box L b d) 0 z
  rw [sub_zero] at he
  rw [weight,← he]
  exact mul_nonneg hh (Predict.openKernel_nonneg (High.J_nonneg hβ _) _ _)

theorem transverse_pair (hk : k ≠ 0) (β h : ℝ) (x y : Torus L b d) :
    mean (spinAction (net L b d β) (High.field N L b d h))
      (fun σ => (σ x).val k * (σ y).val k) = torusKernel 0 k β h (High.box L b d) (y-x) := by
  have hz (i : Torus L b d) : ⟪coord k,High.field N L b d h i⟫_ℝ = 0 := by
    simp [coord_apply,High.field,Direction.north_apply,hk]
  have he := Predict.mean_pair (High.J_symm β (High.box L b d)) hz (coord k) x y
  rw [real_inner_self_eq_norm_sq,coord_norm,one_pow,one_mul] at he
  unfold High.field at he
  rw [High.kernel_eq hk] at he
  simp only [coord_apply] at he
  exact he

namespace Rotated

variable (e : Rotated E k)

include e

theorem pairing (β h : ℝ) (A B : Finset (Torus L b d)) :
    mean (spinAction (net L b d β) (High.field N L b d h))
      (fun σ => beam E h A σ * beam E h B σ) = h * ∑ x ∈ A, ∑ y ∈ B, weight k β h (y-x) := by
  let f (x y : Torus L b d) (σ : Torus L b d → Spin N) :=
    h * (σ x).val k * (h * (σ y).val k)
  have hf (x y) : Continuous (f x y) := by unfold f; fun_prop
  simp only [e.eval,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [mean_sum continuous_spinAction A (fun x σ => ∑ y ∈ B, f x y σ)
    (fun x => continuous_finsetSum _ fun y _ => hf x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mean_sum continuous_spinAction B (f x) (hf x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : f x y = fun σ => h * (h * ((σ x).val k * (σ y).val k)) := by
    funext σ
    unfold f
    ring
  rw [he,mean_const_mul,mean_const_mul,transverse_pair e.transverse]
  rfl

theorem demand (hN : 2 ≤ N.val) (β h : ℝ) (B : Finset (Torus L b d)) (i : Torus L b d) :
    mean (spinAction (net L b d β) (High.field N L b d h))
      (endpoint (net L b d β) (High.field N L b d h) E.p (mark h B) i) =
        (∑ y ∈ B, weight k β h (y-i)) / Real.sqrt 2 := by
  have hz (x : Torus L b d) : ⟪High.field N L b d h x,coord k⟫_ℝ = 0 := by
    rw [real_inner_comm,coord_apply]
    simp [High.field,Direction.north_apply,e.transverse]
  rw [mean_endpoint hN (High.J_symm β _) E.norm_p (coord_norm k) hz]
  simp only [mark,ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    along,vectors,coord_apply,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [transverse_pair e.transverse,weight,div_mul_eq_mul_div]

theorem singleton {l v : ℝ} (hl : 0 ≤ l) (hx : Envelope (net L b d β) (High.field N L b d h) E h l v X)
    (z : Torus L b d) (hz : v ≤ (separation z : ℝ)) :
    h^2 * torusKernel 0 k β h (High.box L b d) z ≤ X := by
  have he : apart v {0} {z} := by simpa [apart] using hz
  have hs : Confined (L := L) (b := b) (d := d) l {0} :=
    ⟨0,Finset.singleton_subset_iff.mpr (self_mem_disk (by positivity) _)⟩
  have hm := (hx _ _ hs he).2
  simpa only [e.pairing,Finset.sum_singleton,sub_zero,weight,pow_two,mul_assoc] using hm

end Rotated

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
