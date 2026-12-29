module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Code
public import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.MeasureTheory.Integral.Pi

/-! Two code records sampled from their conditional laws given a common record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Record

open Filter MeasureTheory ProbabilityTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def pairChart (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → Product.Code)
    (x : Fin 2 → Ω → Product.Code) (hc : Measurable c) (hx : ∀ i, Measurable (x i))
    (s : Set (Product.Code × (Fin 2 → Product.Code))) (hs : MeasurableSet s) :
    Product.Chart (Fin 2) Product.Code Product.Code where
  base := μ.map c
  prob := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  slot i := (μ.map (fun ω => (c ω,x i ω))).condKernel
  markov i := by
    let := (Measure.isProbabilityMeasure_map_iff (hc.prodMk (hx i)).aemeasurable
      (μ := μ)).2 inferInstance
    infer_instance
  event := s
  measurable := hs

private theorem integrable_unit {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {f : X → ℝ}
    (hf : Measurable f) (hbf : ∀ z, |f z| ≤ 1) : Integrable f ν :=
  memLp_one_iff_integrable.mp (MemLp.of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hbf z))

private theorem integral_unit {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {f : X → ℝ} (hbf : ∀ z, |f z| ≤ 1) :
    |∫ z, f z ∂ν| ≤ 1 := by
  simpa [Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := 1)
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hbf z))

private theorem mean_ae (μ : @Measure Ω mΩ) [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {c y : Ω → Product.Code}
    (hc : Measurable[m] c) (hgen : @Generates Ω mΩ μ m c) (hy : Measurable[mΩ] y)
    {f : Product.Code × Product.Code → ℝ} (hf : Measurable f) (hbf : ∀ z, |f z| ≤ 1) :
    (fun ω => ∫ b, f (c ω,b) ∂(@Measure.map Ω _ mΩ _ (fun w => (c w,y w)) μ).condKernel (c ω))
      =ᵐ[μ] μ[fun ω => f (c ω,y ω) | m] := by
  let _ : MeasurableSpace Ω := mΩ
  let ν := μ.map (fun w => (c w,y w))
  let v (a : Product.Code) := ∫ b, f (a,b) ∂ν.condKernel a
  change v ∘ c =ᵐ[μ] μ[fun ω => f (c ω,y ω) | m]
  have hc' : Measurable[mΩ] c := hc.mono hm le_rfl
  have hcy : Measurable[mΩ] (fun w => (c w,y w)) := hc'.prodMk hy
  have hv : Measurable v := (hf.stronglyMeasurable.integral_kernel_prod_right'
    (κ := ν.condKernel)).measurable
  have hbv (a : Product.Code) : |v a| ≤ 1 :=
    integral_unit (ν.condKernel a) fun b => hbf (a,b)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm
    (integrable_unit (ν := μ) (hf.comp hcy) fun ω => hbf (c ω,y ω))
    (fun _ _ _ => (integrable_unit (ν := μ) (hv.comp hc') fun ω => hbv (c ω)).integrableOn)
    ?_ (hv.comp hc).stronglyMeasurable.aestronglyMeasurable
  intro S hS _
  obtain ⟨t,ht,he⟩ := hgen.event (mΩ := mΩ) hm hS
  rw [Measure.restrict_congr_set he]
  change (∫ ω in c ⁻¹' t, v (c ω) ∂μ) = _
  rw [← setIntegral_map (μ := μ) ht hv.aestronglyMeasurable hc'.aemeasurable]
  have hfst : ν.fst = μ.map c := Measure.fst_map_prodMk hc' hy
  have hint : Integrable f ν := integrable_unit hf hbf
  calc
    ∫ a in t, v a ∂μ.map c = ∫ z in t ×ˢ (Set.univ : Set Product.Code), f z ∂ν := by
      rw [← hfst]
      exact Measure.setIntegral_condKernel_univ_right ht hint.integrableOn
    _ = ∫ ω in c ⁻¹' t, f (c ω,y ω) ∂μ := by
      have hpre : (fun ω => (c ω,y ω)) ⁻¹' (t ×ˢ Set.univ) = c ⁻¹' t := by
        ext ω
        simp
      rw [show ν = μ.map (fun w => (c w,y w)) from rfl,
        setIntegral_map (ht.prod MeasurableSet.univ) hf.aestronglyMeasurable hcy.aemeasurable,
        hpre]

/-- The product of the two conditional averages is the product reading of the chart. -/
theorem pair_integral (μ : @Measure Ω mΩ) [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {c : Ω → Product.Code}
    (hc : Measurable[m] c) (hgen : @Generates Ω mΩ μ m c)
    {x : Fin 2 → Ω → Product.Code} (hx : ∀ i, Measurable[mΩ] (x i))
    {s : Set (Product.Code × (Fin 2 → Product.Code))} (hs : MeasurableSet s)
    {f g : Product.Code × Product.Code → ℝ}
    (hf : Measurable f) (hbf : ∀ z, |f z| ≤ 1)
    (hg : Measurable g) (hbg : ∀ z, |g z| ≤ 1) :
    let q := pairChart (mΩ := mΩ) μ c x (hc.mono hm le_rfl) hx s hs
    (∫ z, f (z.1,z.2 0) * g (z.1,z.2 1) ∂q.law) =
      ∫ ω, μ[fun w => f (c w,x 0 w) | m] ω * μ[fun w => g (c w,x 1 w) | m] ω ∂μ := by
  intro q
  let _ : MeasurableSpace Ω := mΩ
  let v (a : Product.Code) := ∫ b, f (a,b) ∂q.slot 0 a
  let w (a : Product.Code) := ∫ b, g (a,b) ∂q.slot 1 a
  have hv : Measurable v := (hf.stronglyMeasurable.integral_kernel_prod_right'
    (κ := q.slot 0)).measurable
  have hw : Measurable w := (hg.stronglyMeasurable.integral_kernel_prod_right'
    (κ := q.slot 1)).measurable
  have hF : Integrable (fun z => f (z.1,z.2 0) * g (z.1,z.2 1)) q.law := by
    refine integrable_unit ((hf.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp
      measurable_snd))).mul (hg.comp (measurable_fst.prodMk ((measurable_pi_apply 1).comp
      measurable_snd)))) ?_
    intro z
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hbf _) (abs_nonneg _)).trans
      (by simpa using hbg (z.1,z.2 1))
  have hB : ∀ a : Product.Code,
      (∫ b, f (a,b 0) * g (a,b 1) ∂Product.joint q.slot a) = v a * w a := by
    intro a
    simpa [Product.joint_apply, Fin.prod_univ_two, v, w] using
      (integral_fintype_prod_eq_prod (fun i b => (![f,g] : Fin 2 → _ ) i (a,b))
        (μ := fun i => q.slot i a))
  calc
    (∫ z, f (z.1,z.2 0) * g (z.1,z.2 1) ∂q.law) = ∫ a, v a * w a ∂μ.map c := by
      change (∫ z, f (z.1,z.2 0) * g (z.1,z.2 1)
        ∂q.base.compProd (Product.joint q.slot)) = ∫ a, v a * w a ∂q.base
      rw [Measure.integral_compProd hF]
      exact integral_congr_ae (Eventually.of_forall hB)
    _ = ∫ ω, v (c ω) * w (c ω) ∂μ :=
      integral_map (hc.mono hm le_rfl).aemeasurable (hv.mul hw).aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [mean_ae (mΩ := mΩ) μ hm hc hgen (hx 0) hf hbf,
        mean_ae (mΩ := mΩ) μ hm hc hgen (hx 1) hg hbg] with ω h₀ h₁
      exact congrArg₂ (· * ·) h₀ h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Record
end
