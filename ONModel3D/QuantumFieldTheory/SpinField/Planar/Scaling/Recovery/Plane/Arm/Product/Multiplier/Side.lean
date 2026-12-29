module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Definition
import Mathlib.MeasureTheory.PiSystem

/-! The single-coordinate side records generate the joint record.
Commutation with their restrictions extends through finite intersections
and then through the measurable sigma algebra. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory MeasurableSpace
open scoped InnerProductSpace

section Restriction

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private theorem cut_congr {s t : Set X} {hs : MeasurableSet s} {ht : MeasurableSet t}
    (h : s = t) : cut μ s hs = cut μ t ht := by
  subst t
  rfl

private theorem cut_univ : cut μ Set.univ MeasurableSet.univ = 1 := by
  ext1 x
  apply Lp.ext
  change ⇑(cut μ Set.univ MeasurableSet.univ x) =ᵐ[μ] ⇑x
  simpa only [Set.indicator_univ] using cut_ae μ Set.univ MeasurableSet.univ x

private theorem inner_cut (s : Set X) (hs : MeasurableSet s) (x y : Lp ℂ 2 μ) :
    ⟪cut μ s hs x, y⟫_ℂ = ∫ ω in s, ⟪x ω, y ω⟫_ℂ ∂μ := by
  rw [L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [cut_ae μ s hs x] with ω he
  rw [he]
  by_cases h : ω ∈ s <;> simp [h]

private theorem commute_iff_integrals (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (s : Set X) (hs : MeasurableSet s) :
    Commute T (cut μ s hs) ↔
      ∀ x y : Lp ℂ 2 μ,
        (∫ ω in s, ⟪x ω, (T.adjoint y) ω⟫_ℂ ∂μ) =
          ∫ ω in s, ⟪(T x) ω, y ω⟫_ℂ ∂μ := by
  have hleft (x y : Lp ℂ 2 μ) : ⟪(T * cut μ s hs) x, y⟫_ℂ =
      ∫ ω in s, ⟪x ω, (T.adjoint y) ω⟫_ℂ ∂μ := by
    change ⟪T (cut μ s hs x), y⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, inner_cut]
  have hright (x y : Lp ℂ 2 μ) : ⟪(cut μ s hs * T) x, y⟫_ℂ =
      ∫ ω in s, ⟪(T x) ω, y ω⟫_ℂ ∂μ :=
    inner_cut μ s hs (T x) y
  constructor
  · intro h x y
    rw [← hleft, ← hright, h.eq]
  · intro h
    show T * cut μ s hs = cut μ s hs * T
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [hleft, hright]
    exact h x y

private theorem commute_generated (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    {P : Set (Set X)} (hgen : ‹MeasurableSpace X› = generateFrom P) (hpi : IsPiSystem P)
    (h : ∀ s ∈ P, ∀ hs : MeasurableSet s, Commute T (cut μ s hs))
    (s : Set X) (hs : MeasurableSet s) : Commute T (cut μ s hs) := by
  refine MeasurableSpace.induction_on_inter (C := fun s hs => Commute T (cut μ s hs))
    hgen hpi ?_ ?_ ?_ ?_ s hs
  · apply (commute_iff_integrals μ T _ _).mpr
    intro x y
    simp
  · intro t ht
    exact h t ht _
  · intro t ht hT
    apply (commute_iff_integrals μ T _ _).mpr
    intro x y
    have htotal : (∫ ω, ⟪x ω, (T.adjoint y) ω⟫_ℂ ∂μ) =
        ∫ ω, ⟪(T x) ω, y ω⟫_ℂ ∂μ := by
      rw [← L2.inner_def, ← L2.inner_def, ContinuousLinearMap.adjoint_inner_right]
    rw [setIntegral_compl ht (L2.integrable_inner x (T.adjoint y)),
      setIntegral_compl ht (L2.integrable_inner (T x) y), htotal,
      (commute_iff_integrals μ T t ht).mp hT x y]
  · intro t hd ht hT
    apply (commute_iff_integrals μ T _ _).mpr
    intro x y
    rw [integral_iUnion ht hd (L2.integrable_inner x (T.adjoint y)).integrableOn,
      integral_iUnion ht hd (L2.integrable_inner (T x) y).integrableOn]
    exact tsum_congr fun i => (commute_iff_integrals μ T (t i) (ht i)).mp (hT i) x y

private theorem commute_finset {ι : Type*} [Fintype ι] (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (s : ι → Set X) (F : Finset ι) (hs : ∀ i ∈ F, MeasurableSet (s i))
    (h : ∀ i (hi : i ∈ F), Commute T (cut μ (s i) (hs i hi)))
    (ht : MeasurableSet (⋂ i ∈ F, s i)) : Commute T (cut μ (⋂ i ∈ F, s i) ht) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have he : (⋂ i ∈ (∅ : Finset ι), s i) = Set.univ := by simp
    rw [cut_congr μ (ht := MeasurableSet.univ) he, cut_univ]
    exact Commute.one_right T
  | @insert i F hnot ih =>
    have hsub (j : ι) (hj : j ∈ F) : j ∈ insert i F := Finset.mem_insert_of_mem hj
    have hF : MeasurableSet (⋂ j ∈ F, s j) :=
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => hs j (hsub j hj)
    have hi := hs i (Finset.mem_insert_self i F)
    have hcut := cut_congr μ (hs := ht) (ht := hi.inter hF) (Finset.set_biInter_insert i F s)
    rw [hcut, ← cut_mul μ (s i) (⋂ j ∈ F, s j) hi hF]
    exact (h i (Finset.mem_insert_self i F)).mul_right
      (ih (fun j hj => hs j (hsub j hj)) (fun j hj => h j (hsub j hj)) hF)

end Restriction

section Side

variable {ι C X : Type*} [MeasurableSpace C] [MeasurableSpace X]

private theorem measurable_side (i : ι) :
    Measurable (fun z : C × (ι → X) => (z.1, z.2 i)) :=
  measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)

private theorem side_generate [Nonempty ι] :
    (inferInstance : MeasurableSpace (C × (ι → X))) =
      ⨆ i : ι, MeasurableSpace.comap (fun z : C × (ι → X) => (z.1, z.2 i)) inferInstance := by
  let M (i : ι) := MeasurableSpace.comap (fun z : C × (ι → X) => (z.1, z.2 i)) inferInstance
  let ambient : MeasurableSpace (C × (ι → X)) := inferInstance
  refine le_antisymm ?_ (iSup_le fun i => measurable_iff_comap_le.mp (measurable_side i))
  let _ : MeasurableSpace (C × (ι → X)) := ⨆ i, M i
  have h (i : ι) : Measurable (fun z : C × (ι → X) => (z.1, z.2 i)) :=
    measurable_iff_comap_le.mpr (le_iSup M i)
  have hf : Measurable (Prod.fst : C × (ι → X) → C) := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hfst : Measurable (Prod.fst : C × X → C) := measurable_fst
    exact hfst.comp (h i)
  have hg : Measurable (Prod.snd : C × (ι → X) → (ι → X)) := by
    have hsnd : Measurable (Prod.snd : C × X → X) := measurable_snd
    exact Measurable.of_eval fun i => hsnd.comp (h i)
  have hId : @Measurable (C × (ι → X)) (C × (ι → X)) (⨆ i, M i) ambient id := hf.prodMk hg
  have he := measurable_iff_comap_le.mp hId
  rwa [MeasurableSpace.comap_id] at he

theorem Chart.commute_all [Fintype ι] [Nonempty ι] (q : Chart ι C X)
    (T : Lp ℂ 2 q.law →L[ℂ] Lp ℂ 2 q.law)
    (h : ∀ (i : ι) (s : Set (C × X)) (hs : MeasurableSet s),
      Commute T (cut q.law ((fun z : C × (ι → X) => (z.1, z.2 i)) ⁻¹' s)
        ((measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)) hs)))
    (s : Set (C × (ι → X))) (hs : MeasurableSet s) : Commute T (cut q.law s hs) := by
  classical
  let M (i : ι) := MeasurableSpace.comap (fun z : C × (ι → X) => (z.1, z.2 i)) inferInstance
  let P := piiUnionInter (fun i => {t | MeasurableSet[M i] t}) Set.univ
  have hgen : (inferInstance : MeasurableSpace (C × (ι → X))) = generateFrom P :=
    side_generate.trans (by
      simpa only [Set.mem_univ, iSup_pos] using
        (generateFrom_piiUnionInter_measurableSet M Set.univ).symm)
  have hpi : IsPiSystem P := isPiSystem_piiUnionInter _ (fun i => @isPiSystem_measurableSet _ (M i)) _
  have hm (i : ι) : M i ≤ (inferInstance : MeasurableSpace (C × (ι → X))) :=
    measurable_iff_comap_le.mp (measurable_side i)
  refine commute_generated q.law T hgen hpi ?_ s hs
  rintro _ ⟨a, _, U, hU, rfl⟩ ht
  have hF (i : ι) (hi : i ∈ a) : MeasurableSet (U i) := hm i _ (hU i hi)
  have hC (i : ι) (hi : i ∈ a) : Commute T (cut q.law (U i) (hF i hi)) := by
    obtain ⟨v, hv, huv⟩ := measurableSet_comap.mp (hU i hi)
    rw [← cut_congr q.law (hs := measurable_side i hv) (ht := hF i hi) huv]
    exact h i v hv
  exact commute_finset q.law T U a hF hC ht

end Side

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
