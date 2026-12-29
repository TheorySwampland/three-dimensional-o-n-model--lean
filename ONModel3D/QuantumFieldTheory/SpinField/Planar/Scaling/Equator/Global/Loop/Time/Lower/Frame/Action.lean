module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Character
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Coordinates

/-! Intrinsic phase actions in physical four-hole coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter
open Recovery.Plane.Arm.Product (Chart)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Classical

variable {C X : Type*} [MeasurableSpace C] [MeasurableSpace X] [StandardBorelSpace X]
    {q : Chart (Fin 4) C X}
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Ω : H} {j : E →ₗᵢ[ℂ] H} (e : Recovery.Plane.Arm.Product.Coordinates q Ω j)
    {f g : C → Phase}

theorem value_mul (u v : Phase) (i : Quad) : value (u * v) i = value u i * value v i := by
  simp only [value,Pi.mul_apply]
  ac_rfl

theorem value_inv (u : Phase) (i : Quad) : value u⁻¹ i = (value u i)⁻¹ := by
  simp only [value,Pi.inv_apply,mul_inv]

theorem admissible_one (q : Chart (Fin 4) C X) : Admissible q 1 := by
  refine ⟨measurable_const,fun c i _ => ?_⟩
  simp [value]

theorem Admissible.mul (hf : Admissible q f) (hg : Admissible q g) :
    Admissible q (f * g) := by
  refine ⟨hf.measurable.mul hg.measurable,fun c i hi => ?_⟩
  rw [Pi.mul_apply,value_mul,hf.respects c i hi,hg.respects c i hi,one_mul]

theorem Admissible.inv (hf : Admissible q f) : Admissible q f⁻¹ := by
  refine ⟨hf.measurable.inv,fun c i hi => ?_⟩
  rw [Pi.inv_apply,value_inv,hf.respects c i hi,inv_one]

/-- Multiplication by the four phases in physical coordinates. -/
def act (hf : Admissible q f) : Motion H :=
  rotate e.U (weight q f) (measurable_weight q hf.measurable)

theorem act_one : act e (admissible_one q) = 1 :=
  (rotate_congr e.U (weight q 1) (fun _ => 1) (measurable_weight q measurable_const)
    measurable_const (.of_forall fun _ => by simp [weight,value])).trans (rotate_one e.U)

theorem act_mul (hf : Admissible q f) (hg : Admissible q g) :
    act e (hf.mul hg) = act e hf * act e hg := by
  unfold act
  rw [← rotate_mul]
  exact rotate_congr _ _ _ _ _ (.of_forall fun z => value_mul (f z.1) (g z.1) _)

theorem act_inv (hf : Admissible q f) : act e hf.inv = (act e hf)⁻¹ := by
  unfold act
  rw [← rotate_inv]
  exact rotate_congr _ _ _ _ _ (.of_forall fun z => value_inv (f z.1) _)

theorem act_ae (hf : Admissible q f) (x : H) :
    ⇑(e.U.symm (act e hf x)) =ᵐ[q.law] fun z => (weight q f z : ℂ) * e.U.symm x z :=
  rotate_ae e.U _ _ x

theorem act_vacuum (h : Sections q) (hf : Admissible q f) : act e hf Ω = Ω := by
  apply e.U.symm.injective
  apply Lp.ext
  filter_upwards [act_ae e hf Ω,e.vacuum,weight_on_event q h hf] with z hz hv hw
  rw [hz]
  by_cases h' : e.U.symm Ω z = 0
  · rw [h',mul_zero]
  · rw [hw (hv.mp h'),Circle.coe_one,one_mul]

/-- The common fixed vectors of the intrinsic four-hole phases are magnetic. -/
theorem act_fixed (h : Sections q) (x : H)
    (hx : ∀ f : C → Phase, ∀ hf : Admissible q f, act e hf x = x) :
    x ∈ range j := by
  obtain ⟨a,ha,hsep⟩ := separating q h
  have hall : ∀ᵐ z ∂q.law, ∀ i, e.U.symm x z =
      (weight q (a i) z : ℂ) * e.U.symm x z := by
    refine ae_all_iff.mpr fun i => ?_
    have hi := act_ae e (ha i) x
    rw [hx _ (ha i)] at hi
    exact hi
  suffices e.U (e.U.symm x) ∈ range j by rwa [e.U.apply_symm_apply] at this
  apply (e.support _).mpr
  filter_upwards [hall,hsep] with z hz hs he
  obtain ⟨i,hi⟩ := hs he
  by_contra hn
  apply hi
  exact Circle.coe_eq_one.mp (mul_right_cancel₀ hn ((hz i).symm.trans (one_mul _).symm))

variable [CompleteSpace H]

theorem act_mem {D : VonNeumannAlgebra H} (he : e.In D) (hf : Admissible q f) :
    (act e hf).toLinearIsometry.toContinuousLinearMap ∈ D := by
  rw [act,rotate_conj]
  exact he _ _ _

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
