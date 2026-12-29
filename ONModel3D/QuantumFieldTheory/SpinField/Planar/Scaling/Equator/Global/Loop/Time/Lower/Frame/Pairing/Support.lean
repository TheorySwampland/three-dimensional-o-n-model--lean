module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Pairing.Reset
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Equate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Pair

/-! Exchange of the control windows between magnetic projections forces the
rectangle rule on the magnetic support of a two-hole chart. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Arm.Product (Chart Code multiplier multiplier_ae)
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : FieldLaw 2}

section Projection

variable {ι F : Type*} [Fintype ι] {C X : Type*} [MeasurableSpace C] [MeasurableSpace X]
    {q : Chart ι C X} {Ω : H} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {j : E →ₗᵢ[ℂ] H} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [Fintype ι] [MeasurableSpace C] [MeasurableSpace X] in
/-- An indicator is bounded by one. -/
theorem support_bound (S : Set (C × (ι → X))) :
    ∃ K : ℝ, ∀ z, ‖S.indicator (fun _ => (1:ℂ)) z‖ ≤ K :=
  ⟨1,fun z => by by_cases h : z ∈ S <;> simp [h]⟩

/-- Multiplication by the support is the orthogonal projection onto the magnetic image. -/
theorem support_projection (e : Planar.Recovery.Plane.Arm.Product.Coordinates q Ω j)
    (J : F →ₗᵢ[ℂ] H) (hJ : range J = range j) :
    e.U.conjStarAlgEquiv (multiplier q.law (q.event.indicator fun _ => 1)
      (measurable_const.indicator q.measurable) (support_bound _)) =
        J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint := by
  let A := multiplier q.law (q.event.indicator fun _ => (1:ℂ))
    (measurable_const.indicator q.measurable) (support_bound _)
  have hA (f : q.space) : ⇑(A f) =ᵐ[q.law] q.event.indicator ⇑f := by
    filter_upwards [multiplier_ae q.law (q.event.indicator fun _ => (1:ℂ))
      (measurable_const.indicator q.measurable) (support_bound _) f] with z hz
    rw [hz]
    by_cases h : z ∈ q.event <;> simp [h]
  apply ContinuousLinearMap.ext
  intro x
  let f := e.U.symm x
  have hx : x = e.U (A f) + e.U (f - A f) := by
    rw [← map_add,add_sub_cancel]
    exact (e.U.apply_symm_apply x).symm
  have hr : e.U (A f) ∈ range J := by
    rw [hJ,e.support]
    filter_upwards [hA f] with z hz hn
    rw [hz,indicator_of_notMem hn]
  have hort (y : F) : ⟪J y,e.U (f - A f)⟫_ℂ = 0 := by
    obtain ⟨g,hg⟩ := e.U.surjective (J y)
    have hs : ∀ᵐ z ∂q.law, z ∉ q.event → g z = 0 :=
      (e.support g).mp (by rw [hg,← hJ]; exact mem_range_self y)
    rw [← hg,e.U.inner_map_map,L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hs,hA f,Lp.coeFn_sub f (A f)] with z h₁ h₂ h₃
    rw [h₃,Pi.sub_apply,h₂]
    by_cases h : z ∈ q.event
    · simp [h]
    · simp [h₁ h]
  have hz : J.toContinuousLinearMap.adjoint (e.U (f - A f)) = 0 := by
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right,inner_zero_right]
    exact hort y
  obtain ⟨y,hy⟩ := hr
  have hadj : J.toContinuousLinearMap.adjoint (J y) = y :=
    congrArg (fun T : F →L[ℂ] F => T y) J.adjoint_comp_self
  change e.U (A (e.U.symm x)) = J (J.toContinuousLinearMap.adjoint x)
  conv_rhs => rw [hx,map_add,hz,add_zero,← hy,hadj,hy]

end Projection

variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {j : space μ →ₗᵢ[ℂ] H} {X Y X' Y' : Set ℂ}

/-- If the two control window algebras exchange between magnetic projections,
the support has the rectangle rule for almost every pair of samples. -/
theorem Resetting.corners (P : Resetting Ω M D j X Y X' Y') {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (J : F →ₗᵢ[ℂ] H) (hJ : range J = range j)
    (h : ∀ A ∈ M X', ∀ B ∈ M Y',
      let p := J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint
      p * A * p * B * p = p * B * p * A * p) :
    ∀ᵐ c ∂P.q.base, ∀ᵐ b ∂P.q.slot 1 c, ∀ᵐ b' ∂P.q.slot 1 c, ∀ᵐ a ∂P.q.slot 0 c, ∀ᵐ a' ∂P.q.slot 0 c,
      (c,![a,b]) ∈ P.q.event → (c,![a',b']) ∈ P.q.event →
        ((c,![a',b]) ∈ P.q.event ↔ (c,![a,b']) ∈ P.q.event) := by
  let q := P.q
  let Q := twoSlots q P.T P.base P.slot_first P.slot_second
  let W := Q.trans P.e.U
  let f : Code × (Fin 2 → Code) → ℂ := q.event.indicator fun _ => 1
  have hf : Measurable f := measurable_const.indicator q.measurable
  have hb : ∃ K : ℝ, ∀ z, ‖f z‖ ≤ K := support_bound q.event
  let p := P.e.U.conjStarAlgEquiv (multiplier q.law f hf hb)
  have hp : p = J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint :=
    support_projection P.e J hJ
  have hc : p * W.conjStarAlgEquiv P.left * p * W.conjStarAlgEquiv P.right * p =
      p * W.conjStarAlgEquiv P.right * p * W.conjStarAlgEquiv P.left * p :=
    P.clause (fun _ => f) (fun _ => hf) (fun _ => hb) fun A hA B hB => by
      change p * A * p * B * p = p * B * p * A * p
      rw [hp]
      exact h A hA B hB
  let g (z : Code × Code × Code) : ℂ := f (z.1,![z.2.1,z.2.2])
  have hg : Measurable g := hf.comp twoSlotsCoords.symm.measurable
  have bg (z : Code × Code × Code) : ‖g z‖ ≤ 1 := by
    by_cases hz : (z.1,![z.2.1,z.2.2]) ∈ q.event <;> simp [g,f,hz]
  have hpull : W.conjStarAlgEquiv.symm p = multiplier P.T.law g hg ⟨1,bg⟩ := by
    have hs := twoSlots_conj q P.T P.base P.slot_first P.slot_second f hf hb
    have hs' : multiplier q.law f hf hb = Q.conjStarAlgEquiv (multiplier P.T.law g hg ⟨1,bg⟩) := by
      rw [← LinearIsometryEquiv.symm_conjStarAlgEquiv] at hs
      exact (StarAlgEquiv.apply_symm_apply Q.conjStarAlgEquiv _).symm.trans
        (congrArg Q.conjStarAlgEquiv hs)
    have hw : p = W.conjStarAlgEquiv (multiplier P.T.law g hg ⟨1,bg⟩) := by
      change P.e.U.conjStarAlgEquiv (multiplier q.law f hf hb) = (Q.trans P.e.U).conjStarAlgEquiv _
      rw [LinearIsometryEquiv.conjStarAlgEquiv_trans,StarAlgEquiv.trans_apply,hs']
    rw [hw,StarAlgEquiv.symm_apply_apply]
  have hprod := congrArg W.conjStarAlgEquiv.symm hc
  simp only [map_mul,hpull,StarAlgEquiv.symm_apply_apply] at hprod
  have hpair := P.T.equate P.left P.right P.acts_left P.acts_right g g g g g g
    hg hg hg bg bg bg hg hg hg bg bg bg hprod
  have hm : MeasurableSet {z : Planar.Recovery.Plane.Arm.Product.Reset.Pair Code Code Code |
      g (z.1,z.2.1) * g (z.1,z.2.2.1,z.2.1.2) * g (z.1,z.2.2) =
        g (z.1,z.2.1) * g (z.1,z.2.1.1,z.2.2.2) * g (z.1,z.2.2)} := by
    apply measurableSet_eq_fun
    · exact ((hg.comp (measurable_fst.prodMk measurable_snd.fst)).mul (hg.comp
        (measurable_fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.fst.snd)))).mul
          (hg.comp (measurable_fst.prodMk measurable_snd.snd))
    · exact ((hg.comp (measurable_fst.prodMk measurable_snd.fst)).mul (hg.comp
        (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd.snd)))).mul
          (hg.comp (measurable_fst.prodMk measurable_snd.snd))
  have hae := (P.T.pairs_ae hm).mp hpair
  rw [P.base,P.slot_first,P.slot_second] at hae
  filter_upwards [hae] with c hc'
  filter_upwards [hc'] with b hb'
  filter_upwards [hb'] with b' hb''
  filter_upwards [hb''] with a ha
  filter_upwards [ha] with a' hcorner hleft hright
  by_cases hmid : (c,![a',b]) ∈ q.event <;> by_cases hmid' : (c,![a,b']) ∈ q.event <;>
    simp [g,f,q,hleft,hright,hmid,hmid'] at hcorner ⊢

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
