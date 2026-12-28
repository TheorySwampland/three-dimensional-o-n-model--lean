module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse.Draw

/-! Both pairs of ordinary endpoints are far from both centers
when the centers lie within the inner exit scale. The four labels
need not be distinct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open NonGaussian Scaling.Record
open Scaling.Record.Contact (Annulus)
open StatisticalMechanics.PhaseDiagram

variable {V : Annulus} {N j : ℕ} {x y : Cell N} {U W : Cell N × Cell N}

theorem rim_gap (hm : 20 ≤ V.a * 2^V.L) (hj : V.L ≤ j)
    {z : Site} {a : Cell N} (ha : a ∈ rim V N j z) :
    10 * (2:ℝ)^(j-V.L) ≤ dist a.val z := by
  have h := Contact.space hm (show j-V.L + V.L ≤ j by omega)
  rw [Nat.cast_pow,Nat.cast_two] at h
  rw [dist_eq_norm]
  linarith only [h,(Finset.mem_filter.mp ha).2.2.1]

theorem get_rim {z : Site} (hu : U ∈ Saving.ends V N j z) (i : Bool) :
    Reverse.get U i ∈ rim V N j z := by
  cases i
  · exact (Finset.mem_product.mp hu).1
  exact (Finset.mem_product.mp hu).2

theorem ends_rim (hu : U ∈ Saving.ends V N j x.val) (hw : W ∈ Saving.ends V N j y.val)
    {a : Cell N} (ha : a ∈ ends U W) : a ∈ rim V N j x.val ∨ a ∈ rim V N j y.val := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hu
  obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp hw
  simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact .inl h₁
  · exact .inl h₂
  · exact .inr h₃
  exact .inr h₄

theorem ends_far (hm : 20 ≤ V.a * 2^V.L) (hj : V.L ≤ j)
    (hu : U ∈ Saving.ends V N j x.val) (hw : W ∈ Saving.ends V N j y.val)
    (hy : dist y.val x.val ≤ (2:ℝ)^(j-V.L))
    {a : Cell N} (ha : a ∈ ends U W) :
    9 * (2:ℝ)^(j-V.L) ≤ dist a.val x.val ∧ 9 * (2:ℝ)^(j-V.L) ≤ dist a.val y.val := by
  have he := show 0 < (2:ℝ)^(j-V.L) by positivity
  rcases ends_rim hu hw ha with h|h
  · have hg := rim_gap hm hj h
    exact ⟨by linarith only [hg,he],by linarith only [hg,hy,dist_triangle a.val y.val x.val]⟩
  have hg := rim_gap hm hj h
  exact ⟨by linarith only [hg,hy,dist_triangle a.val x.val y.val,dist_comm x.val y.val],
    by linarith only [hg,he]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
