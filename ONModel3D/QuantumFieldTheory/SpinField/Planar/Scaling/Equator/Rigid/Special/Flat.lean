module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Flow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Affine

/-! # Flat and exterior regions of the averaged velocity

Close to a mark the softened lattice potential still has the
prescribed affine increments. Far from every mark all fluxes vanish
throughout the averaging box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Finset QFTInfra.Foundation
open Selection.Observation.Estimate
open Ward (curl)
open Ward.Blur (triple_eq triple_curl)
open Discrete.Cover (Layout box_le)
open Stress.Fixed.Construction.Displacement renaming step → unitStep
open Stress.Fixed.Construction.Displacement (step_mem negative_mem step_self)
open Trace.Difference (delta)

variable {n m M r H : ℕ} {x : Fin n → Site} {y z : Site}

private theorem atom_far (v : Point 2) (hy : y-z ∉ box (2*(H+2)+1)) (j : Fin 3) :
    curl (atom H z v) j y = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨hp,hm⟩ := Contact.inactive (by omega : 0 < H+2) hy k
  rw [show y-z+unitStep k = y+unitStep k-z by abel] at hp
  rw [show y-z-unitStep k = y-unitStep k-z by abel] at hm
  have he (i r) : delta k (atom H z v i r) y = 0 := by
    change atom H z v i r (y + unitStep k) - atom H z v i r (y - unitStep k) = _
    simp [atom,Contact.flux,hp,hm]
  rw [he,he,sub_zero]

theorem flow_far (p : Layout m H M x) (hr : 3*r ≤ m) (v : Fin n → Point 2)
    (y : Site) (hy : ∀ k, y-x k ∉ box (4*H)) (j : Fin 3) :
    flow H r x v j y = 0 := by
  change curl (fun i k => Ward.Blur.triple r (tensor H x v i k)) j y = _
  rw [← triple_curl r (tensor H x v) j]
  refine triple_eq hr fun w hw => ?_
  refine (Ward.curl_sum (fun k => atom H (x k) (v k)) j (y+w)).trans ?_
  refine sum_eq_zero fun i _ => atom_far (v i) ?_ j
  intro hs
  apply hy i
  rw [show y-x i = y+w-x i + -w by abel]
  have hn : -w ∈ box m := by simpa only [mem_box_norm,norm_neg] using hw
  exact box_le (by have := p.wide; have := p.room; omega : 2*(H+2)+1 + m ≤ 4*H)
    (Stress.Fixed.Construction.Displacement.add_mem hs hn)

private theorem delta_affine {F : Trace.Difference.Tensor} {v : Point 2}
    (hF : Affine H z v F) (hy : y-z ∈ box (H/2)) (hh : 2 ≤ H)
    (i j k : Fin 3) : delta k (F i j) y = slope v i j k := by
  have hp : y + unitStep k - z ∈ box H := by
    rw [show y + unitStep k - z = y-z + unitStep k by abel]
    exact box_le (by omega : H/2+1 ≤ H) (Stress.Fixed.Construction.Displacement.add_mem hy (step_mem k))
  have hm : y - unitStep k - z ∈ box H := by
    rw [show y - unitStep k - z = y-z + -unitStep k by abel]
    exact box_le (by omega : H/2+1 ≤ H) (Stress.Fixed.Construction.Displacement.add_mem hy (negative_mem k))
  change F i j (y + unitStep k) - F i j (y - unitStep k) = _
  rw [hF i j _ hp,hF i j _ hm]
  simp only [slope,Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub]
  by_cases he : j = k
  · subst k
    rw [step_self,Int.cast_one,ite_eq_left rfl]
    ring
  simp [he,Stress.Fixed.Construction.Displacement.step_other (Ne.symm he)]

theorem flow_near (p : Layout m H M x) (hr : 3*r ≤ m) (v : Fin n → Point 2)
    (k : Fin n) (y : Site) (hy : y-x k ∈ box (H/4)) (j : Fin 3) :
    flow H r x v j y = v k j := by
  have hf := (tensor_affine p v k).soft (by have := p.room; omega) hr
  have he := delta_affine hf (y := y) (by rw [Nat.div_div_eq_div_mul]; exact hy)
    (by have := p.wide; omega)
  rw [flow,curl]
  simp only [he,slope_curl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
