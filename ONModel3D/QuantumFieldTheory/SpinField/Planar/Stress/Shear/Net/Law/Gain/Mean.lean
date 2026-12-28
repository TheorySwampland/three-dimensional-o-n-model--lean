module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Measurement

/-! Absolute first moments on the public design and hidden field.
An integrable pointwise upper bound can be used before summing
weights that depend on the design. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory Filter
open scoped Topology InnerProductSpace
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Response.Root (Weight)
open Fixed.Construction.Posterior

namespace Gain

variable {A : Type} [MeasurableSpace A] {P : Measure A} [IsProbabilityMeasure P]
    {μ : FieldLaw 2} {C D : ℝ} {X Y : A → Field 2 → ℝ}

def Mean (P : Measure A) (μ : FieldLaw 2) (X : A → Field 2 → ℝ) (C : ℝ) : Prop :=
  ∃ F : A → Field 2 → ℝ, (∀ a ω, |X a ω| ≤ F a ω) ∧
    (∀ a, Integrable (F a) μ.toMeasure) ∧
    Integrable (fun a => ∫ ω, F a ω ∂μ.toMeasure) P ∧
    (∫ a, ∫ ω, F a ω ∂μ.toMeasure ∂P) ≤ C

namespace Mean

omit [IsProbabilityMeasure P] in
theorem bound (h : Mean P μ X C) :
    (∫ a, ∫ ω, |X a ω| ∂μ.toMeasure ∂P) ≤ C := by
  obtain ⟨F,hf,hi,hj,he⟩ := h
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => integral_nonneg
    (fun _ => abs_nonneg _)) hj ?_).trans he
  exact Eventually.of_forall fun a => integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (hi a) (Eventually.of_forall (hf a))

omit [IsProbabilityMeasure P] in
theorem mono (h : Mean P μ X C) (hc : C ≤ D) : Mean P μ X D := by
  obtain ⟨F,hf,hi,hj,he⟩ := h
  exact ⟨F,hf,hi,hj,he.trans hc⟩

omit [IsProbabilityMeasure P] in
theorem zero (hc : 0 ≤ C) : Mean P μ (fun _ _ => 0) C :=
  ⟨fun _ _ => 0, fun _ _ => (abs_zero).le, fun _ => integrable_zero _ _ _,
    by simp,by simpa only [integral_zero] using hc⟩

omit [IsProbabilityMeasure P] in
theorem add (h : Mean P μ X C) (g : Mean P μ Y D) :
    Mean P μ (fun a ω => X a ω + Y a ω) (C + D) := by
  obtain ⟨F,hf,hi,hj,he⟩ := h
  obtain ⟨G,hg,hk,hl,hg'⟩ := g
  refine ⟨fun a ω => F a ω + G a ω, fun a ω =>
    (abs_add_le _ _).trans (add_le_add (hf a ω) (hg a ω)),
    fun a => (hi a).add (hk a),?_,?_⟩
  · simp_rw [fun a => integral_add (hi a) (hk a)]
    exact hj.add hl
  · simp_rw [fun a => integral_add (hi a) (hk a)]
    rw [integral_add hj hl]
    exact add_le_add he hg'

omit [IsProbabilityMeasure P] in
theorem scaled (h : Mean P μ X C) (hd : 0 ≤ D)
    (hp : ∀ a ω, |Y a ω| ≤ D * |X a ω|) : Mean P μ Y (D*C) := by
  obtain ⟨F,hf,hi,hj,he⟩ := h
  refine ⟨fun a ω => D*F a ω,fun a ω => (hp a ω).trans
    (mul_le_mul_of_nonneg_left (hf a ω) hd),fun a => (hi a).const_mul _,?_,?_⟩
  · simp_rw [integral_const_mul]
    exact hj.const_mul _
  · simp_rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left he hd

omit [IsProbabilityMeasure P] in
theorem sum {J : Type} [Fintype J] {Z : J → A → Field 2 → ℝ}
    (h : ∀ j, Mean P μ (Z j) C) :
    Mean P μ (fun a ω => ∑ j, Z j a ω) (Fintype.card J * C) := by
  unfold Mean at h
  choose F hf hi hj he using h
  refine ⟨fun a ω => ∑ j, F j a ω, fun a ω =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => hf j a ω)),
    fun a => integrable_finsetSum _ (fun j _ => hi j a),?_,?_⟩
  · simp_rw [fun a => integral_finsetSum Finset.univ (fun j _ => hi j a)]
    exact integrable_finsetSum _ (fun j _ => hj j)
  · simp_rw [fun a => integral_finsetSum Finset.univ (fun j _ => hi j a)]
    rw [integral_finsetSum _ (fun j _ => hj j)]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

omit [IsProbabilityMeasure P] in
theorem congr (h : Mean P μ X C) (he : ∀ a ω, X a ω = Y a ω) : Mean P μ Y C :=
  (show X = Y from funext fun a => funext (he a)) ▸ h

end Mean

end Gain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law
end
