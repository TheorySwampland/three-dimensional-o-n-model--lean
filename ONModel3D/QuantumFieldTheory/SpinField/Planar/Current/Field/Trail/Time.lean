module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Mark

/-! A physical path weighted at both ends by the field. Marking its
absolute occupation at one site gives two real field legs. Two marks
give one intervening physical line, in either of its two orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (g : Bridge.Graph V E) (f : V → ℝ)

/-- Field-to-field paths, before multiplication by the terminal vacuum. -/
def field : Module.End ℝ (Weight V) := ∑ y, f y • route g f y

def time (x : V) : Weight V := 1 - radius x

omit [Fintype V] [DecidableEq V] in
theorem time_nonneg (x : V) : 0 ≤ time x := sub_nonneg.mpr fun q => q.property.2 x

omit [Fintype V] [DecidableEq V] in
theorem time_le (x : V) : time x ≤ 1 := sub_le_self _ (fun q => q.property.1 x)

theorem field_apply (F : Weight V) : field g f F = ∑ y, f y • route g f y F := by
  simp only [field,LinearMap.sum_apply,LinearMap.smul_apply]

theorem field_nonneg (hf : ∀ i, 0 ≤ f i) {F : Weight V} (hF : 0 ≤ F) :
    0 ≤ field g f F := by
  rw [field_apply]
  exact Finset.sum_nonneg fun i _ => smul_nonneg (hf i) (route_nonneg g hf hF i)

theorem mark_field (x : V) (F : Weight V) :
    radius x * field g f F - field g f (radius x * F) = route g f x (route g f x F) := by
  rw [field_apply,field_apply,reverse g f x (route g f x F),Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_smul_comm,← smul_sub,mark_route]

theorem one_time (x : V) (F : Weight V) :
    field g f (time x * F) = time x * field g f F + route g f x (route g f x F) := by
  rw [time,sub_mul,one_mul,map_sub,sub_mul,one_mul,← mark_field]
  abel

theorem two_times (x y : V) (F : Weight V) :
    field g f (time x * (time y * F)) full =
      2 * line g x y (route g f x (route g f y F)) full := by
  let A := route g f x
  let B := route g f y
  have he : radius y * A (A F) - A (A (radius y * F)) = 2 • line g x y (A (B F)) := by
    have h₁ := mark_route g f x y (route g f x F)
    have h₂ := congrArg (route g f x) (mark_route g f x y F)
    rw [map_sub,← line_route] at h₂
    rw [route_comm g f f y x] at h₁
    rw [two_smul]
    refine Eq.trans ?_ (congrArg₂ (· + ·) h₁ h₂)
    unfold A
    abel
  have ht : time y full = 0 := sub_self _
  have hx : time x full = 0 := sub_self _
  have h₃ : A (A (time y * F)) = time y * A (A F) + 2 • line g x y (A (B F)) := by
    rw [time,sub_mul,one_mul,map_sub,map_sub,sub_mul,one_mul,← he]
    abel
  rw [one_time,ContinuousMap.add_apply,ContinuousMap.mul_apply,hx,zero_mul,zero_add]
  change A (A (time y * F)) full = _
  rw [h₃,ContinuousMap.add_apply,ContinuousMap.mul_apply,ht,zero_mul,zero_add,
    ContinuousMap.smul_apply,nsmul_eq_mul,Nat.cast_ofNat]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end
