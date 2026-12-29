module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Coordinates
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cyclic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Every motion in an abelian algebra containing all the coordinate multipliers
is multiplication by a measurable phase. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter
open Recovery.Plane.Arm.Product (Chart multiplier multiplier_ae vanish_of_cyclic)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped InnerProductSpace

section Phase

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem dense_multipliers :
    Dense (range fun T : {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ |
      ∃ f hf hb, T = multiplier μ f hf hb} => T.val (Lp.const 2 μ 1)) := by
  refine (Lp.simpleFunc.denseRange (E := ℂ) (μ := μ) (p := 2) (by norm_num)).mono ?_
  rintro _ ⟨s,rfl⟩
  let g := Lp.simpleFunc.toSimpleFunc s
  have hb : ∃ K : ℝ, ∀ ω, ‖g ω‖ ≤ K := g.exists_forall_norm_le
  refine ⟨⟨multiplier μ g g.measurable hb,_,_,_,rfl⟩,?_⟩
  apply Lp.ext
  filter_upwards [multiplier_ae μ g g.measurable hb (Lp.const 2 μ 1),
    Lp.coeFn_const 2 μ (1 : ℂ), Lp.simpleFunc.toSimpleFunc_eq_toFun s] with ω h₁ h₂ h₃
  rw [h₁,h₂,Function.const_apply,mul_one]
  exact h₃

private theorem unit_modulus (T : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hc : ∀ f hf hb, Commute T.toLinearIsometry.toContinuousLinearMap (multiplier μ f hf hb)) :
    ∀ᵐ ω ∂μ, ‖T (Lp.const 2 μ 1) ω‖ = 1 := by
  let x : Lp ℂ 2 μ := Lp.const 2 μ 1
  let v := T x
  have hv : Integrable (fun ω => (⟪v ω, v ω⟫_ℂ : ℂ)) μ := L2.integrable_inner v v
  have h : (fun ω => (⟪v ω, v ω⟫_ℂ : ℂ)) =ᵐ[μ] fun _ => 1 := by
    refine hv.ae_eq_of_forall_setIntegral_eq _ _ (integrable_const _) fun s hs _ => ?_
    have hb : ∃ K : ℝ, ∀ ω, ‖s.indicator (fun _ => (1:ℂ)) ω‖ ≤ K := ⟨1,fun ω => by
      by_cases h : ω ∈ s <;> simp [h]⟩
    let A := multiplier μ (s.indicator fun _ => (1:ℂ)) (measurable_const.indicator hs) hb
    have he : T (A x) = A v := DFunLike.congr_fun (hc _ _ _).eq x
    have hi : ⟪A v, v⟫_ℂ = ⟪A x, x⟫_ℂ := by
      rw [← he]
      exact T.inner_map_map _ _
    rw [L2.inner_def, L2.inner_def] at hi
    have hl (y : Lp ℂ 2 μ) : (∫ ω, ⟪A y ω, y ω⟫_ℂ ∂μ) = ∫ ω in s, ⟪y ω, y ω⟫_ℂ ∂μ := by
      rw [← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [multiplier_ae μ _ (measurable_const.indicator hs) hb y] with ω hω
      rw [hω]
      by_cases hs' : ω ∈ s <;> simp [hs']
    rw [hl,hl] at hi
    refine hi.trans (setIntegral_congr_ae hs ?_)
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ)] with ω hω _
    rw [hω]
    simp
  filter_upwards [h] with ω hω
  rw [inner_self_eq_norm_sq_to_K] at hω
  have hr : ‖v ω‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hω)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hr

/-- A unitary commuting with every multiplier is multiplication by a phase. -/
theorem exists_phase (T : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (hc : ∀ f hf hb, Commute T.toLinearIsometry.toContinuousLinearMap (multiplier μ f hf hb)) :
    ∃ (F : X → Circle) (hF : Measurable F),
      T.toLinearIsometry.toContinuousLinearMap =
        multiplier μ (fun ω => (F ω : ℂ)) (Circle.measurable_coe.comp hF) ⟨1, fun _ => by simp⟩ := by
  classical
  let x : Lp ℂ 2 μ := Lp.const 2 μ 1
  let v := (Lp.aestronglyMeasurable (T x)).mk _
  have hv : StronglyMeasurable v := (Lp.aestronglyMeasurable (T x)).stronglyMeasurable_mk
  have hvae : ⇑(T x) =ᵐ[μ] v := (Lp.aestronglyMeasurable (T x)).ae_eq_mk
  let G (ω : X) : ℂ := if ‖v ω‖ = 1 then v ω else 1
  have hs : MeasurableSet {ω | ‖v ω‖ = 1} :=
    measurableSet_eq_fun hv.measurable.norm measurable_const
  have hG : Measurable G := Measurable.ite hs hv.measurable measurable_const
  have hn (ω : X) : G ω ∈ Submonoid.unitSphere ℂ := by
    rw [Submonoid.unitSphere, Submonoid.mem_mk]
    change G ω ∈ Metric.sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    by_cases h : ‖v ω‖ = 1 <;> simp [G,h]
  let F (ω : X) : Circle := ⟨G ω,hn ω⟩
  have hF : Measurable F := hG.subtype_mk
  refine ⟨F,hF,sub_eq_zero.mp ?_⟩
  let M := multiplier μ (fun ω => (F ω : ℂ)) (Circle.measurable_coe.comp hF) ⟨1, fun _ => by simp⟩
  refine vanish_of_cyclic x _ dense_multipliers _ ?_ ?_
  · rintro _ ⟨f,hf,hb,rfl⟩
    refine (hc f hf hb).symm.sub_right ?_
    apply ContinuousLinearMap.ext
    intro y
    change multiplier μ f hf hb (M y) = M (multiplier μ f hf hb y)
    apply Lp.ext
    filter_upwards [multiplier_ae μ f hf hb (M y), multiplier_ae μ _ _ _ y,
      multiplier_ae μ _ _ _ (multiplier μ f hf hb y), multiplier_ae μ f hf hb y] with ω h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄]
    ring
  · change T x - M x = 0
    rw [sub_eq_zero]
    apply Lp.ext
    filter_upwards [hvae, unit_modulus T hc, multiplier_ae μ _ _ _ x,
      Lp.coeFn_const 2 μ (1 : ℂ)] with ω h₁ h₂ h₃ h₄
    have hω : ‖v ω‖ = 1 := by rw [← h₁]; exact h₂
    rw [h₃,h₄,h₁,Function.const_apply,mul_one]
    change v ω = G ω
    simp [G,hω]

end Phase

variable {I C X : Type*} [Fintype I] [MeasurableSpace C] [MeasurableSpace X]
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q : Chart I C X} {Ω : H} {j : E →ₗᵢ[ℂ] H}

/-- A magnetic motion is a phase in every coordinate system containing the same multipliers. -/
theorem exists_rotation (e : Recovery.Plane.Arm.Product.Coordinates q Ω j)
    {D : VonNeumannAlgebra H} (hd : D ≤ D.commutant) (he : e.In D) {u : Motion H}
    (hu : u.toLinearIsometry.toContinuousLinearMap ∈ D) :
    ∃ (F : C × (I → X) → Circle) (hF : Measurable F), u = rotate e.U F hF := by
  let T : q.space ≃ₗᵢ[ℂ] q.space := (e.U.trans u).trans e.U.symm
  have hT : e.U.conjStarAlgEquiv T.toLinearIsometry.toContinuousLinearMap =
      u.toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    change e.U (e.U.symm (u (e.U (e.U.symm x)))) = u x
    rw [e.U.apply_symm_apply,e.U.apply_symm_apply]
  obtain ⟨F,hF,hf⟩ := exists_phase T fun f hf hb => by
    have h : Commute (e.U.conjStarAlgEquiv T.toLinearIsometry.toContinuousLinearMap)
        (e.U.conjStarAlgEquiv (multiplier q.law f hf hb)) := by
      rw [hT]
      exact VonNeumannAlgebra.mem_commutant_iff.mp (hd (he f hf hb)) _ hu
    simpa only [StarAlgEquiv.symm_apply_apply] using h.map e.U.conjStarAlgEquiv.symm
  refine ⟨F,hF,LinearIsometryEquiv.ext fun x => ?_⟩
  have h : u.toLinearIsometry.toContinuousLinearMap =
      (rotate e.U F hF).toLinearIsometry.toContinuousLinearMap := by
    rw [← hT,rotate_conj,hf]
  exact DFunLike.congr_fun h x

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
