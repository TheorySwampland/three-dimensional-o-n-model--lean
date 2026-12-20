module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.AngleGram

/-! The real curve determines a self-adjoint generator on the doubled
space. Its primitive belongs to the domain. The curve itself need not
belong to that domain before taking a spectral window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open WithLp Set MeasureTheory intervalIntegral Filter
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Double

def duplicate : H →L[ℂ] Twin H :=
  (prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℂ H).prod (ContinuousLinearMap.id ℂ H))

def embed : H →L[ℂ] Twin H := ((Real.sqrt 2 : ℂ)⁻¹) • duplicate

def read : Twin H →L[ℂ] H := (Real.sqrt 2 : ℂ) • fstL 2 ℂ H H

@[simp] theorem read_embed (x : H) : read (embed x) = x := by
  change (Real.sqrt 2 : ℂ) • ((Real.sqrt 2 : ℂ)⁻¹ • x) = x
  exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (by positivity)) _

theorem norm_embed (x : H) : ‖embed x‖ = ‖x‖ := by
  have hs : ‖duplicate x‖ ^ 2 = ‖x‖ ^ 2 + ‖x‖ ^ 2 := prod_norm_sq_eq_of_L2 (duplicate x)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [embed,smul_apply,norm_smul,mul_pow,hs,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

end Double

namespace AngleGram

variable [CompleteSpace H] {r : ℝ} {V : ℝ → H} (h : AngleGram r V)
include h

theorem primitive_deriv {a : ℝ} (ha : a ∈ Ioo (-r) r) :
    HasDerivAt (fun b => ∫ t in (0:ℝ)..b, V t) (V a) a :=
  integral_hasDerivAt_right (h.integrable ha)
    (h.continuous.stronglyMeasurableAtFilter isOpen_Ioo a ha)
    (h.continuous.continuousAt (isOpen_Ioo.mem_nhds ha))

theorem total_primitive (z : H)
    (hz : ∀ a ∈ Ioo (-r) r, ⟪∫ t in (0:ℝ)..a, V t,z⟫_ℂ = 0) :
    ∀ a ∈ Ioo (-r) r, ⟪V a,z⟫_ℂ = 0 := by
  intro a ha
  let L := (innerSL ℂ z).restrictScalars ℝ
  have hder := L.hasFDerivAt.comp_hasDerivAt a (h.primitive_deriv ha)
  apply inner_eq_zero_symm.mpr
  apply (hder.congr_of_eventuallyEq (f₁ := fun _ => (0:ℂ)) ?_).unique (hasDerivAt_const a _)
  filter_upwards [isOpen_Ioo.mem_nhds ha] with x hx
  exact (inner_eq_zero_symm.mp (hz x hx)).symm

theorem generator :
    ∃ A : Twin H →ₗ.[ℂ] Twin H, IsSelfAdjoint A ∧
      ∀ a ∈ Ioo (-r) r, (Double.embed (∫ t in (0:ℝ)..a, V t),
        Double.embed (V a - V 0)) ∈ A.graph := by
  let Z := {z : H // ∀ a ∈ Ioo (-r) r, ⟪V a,z⟫_ℂ = 0}
  let U := ↥(Ioo (-r) r)
  let X : U ⊕ Z → H := Sum.elim (fun a => ∫ t in (0:ℝ)..a.val, V t) (fun z => z.val)
  let Y : U ⊕ Z → H := Sum.elim (fun a => V a.val - V 0) (fun _ => 0)
  have ht : Double.Total X := by
    intro z hz
    have hmem := h.total_primitive z (fun a ha => hz (.inl ⟨a,ha⟩))
    exact inner_self_eq_zero.mp (hz (.inr ⟨z,hmem⟩))
  have hs (u v : U ⊕ Z) : ⟪Y u,X v⟫_ℂ = ⟪X u,Y v⟫_ℂ := by
    rcases u with a|x <;> rcases v with b|y
    · exact h.symmetric a.property b.property
    · simp [X,Y,inner_sub_left,y.property _ a.property,y.property _ h.zero]
    · simp [X,Y,inner_sub_right,inner_eq_zero_symm.mp (x.property _ b.property),
        inner_eq_zero_symm.mp (x.property _ h.zero)]
    · simp [X,Y]
  obtain ⟨A,hA,he⟩ := Double.exists_extension X Y ht hs
  exact ⟨A,hA,fun a ha =>
    A.graph.smul_mem (Real.sqrt 2 : ℂ)⁻¹ (he (.inl ⟨a,ha⟩))⟩

end AngleGram

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
