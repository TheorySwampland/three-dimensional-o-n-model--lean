module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Embed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Embed.Total
import Mathlib.Tactic.Ring

/-! The square of the root is the density of the true joint law of the
codes with respect to the conditional product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index mesh)
open Scaling.Equator.Contact.Outer.Multiply
open Recovery.Plane.Footprint (J_le)
open Hole (Reading)
open Product (Code)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

/-- Finite laws of the two slots agree when they agree on products of events. -/
theorem ext_slots {C X : Type*} [MeasurableSpace C] [MeasurableSpace X]
    {m m' : Measure (C × (Fin 2 → X))} [IsFiniteMeasure m]
    (h : ∀ (s t : Set (C × X)), MeasurableSet s → MeasurableSet t →
      m {z | (z.1,z.2 0) ∈ s ∧ (z.1,z.2 1) ∈ t} = m' {z | (z.1,z.2 0) ∈ s ∧ (z.1,z.2 1) ∈ t}) : m = m' := by
  have hs : m.map spread = m'.map spread := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.map_apply measurable_spread (hs.prod ht),Measure.map_apply measurable_spread (hs.prod ht)]
    exact h s t hs ht
  have hid : gather ∘ spread = (id : C × (Fin 2 → X) → _) := funext gather_spread
  have hg := congrArg (Measure.map gather) hs
  rwa [Measure.map_map measurable_gather measurable_spread,
    Measure.map_map measurable_gather measurable_spread,hid,Measure.map_id,Measure.map_id] at hg

/-- The joint record of the common part and both slots. -/
def Codes.joint {μ : FieldLaw 2} {X Y : Set ℂ} (C : Codes μ X Y) (φ : Field 2) : Code × (Fin 2 → Code) :=
  (C.c φ,fun i => C.x i φ)

theorem Codes.measurable_joint {μ : FieldLaw 2} {X Y : Set ℂ} (C : Codes μ X Y) : Measurable C.joint :=
  C.ambient_c.prodMk (Measurable.of_eval C.ambient_x)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {U : Ultrafilter ℕ}

theorem state_pair (hν : IsFreeBoundaryState betaChi ν)
    (hπ : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure) (hG : MeasurePreserving G ρ μ.toMeasure)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U) {D E : Set ℂ} {b c : ℕ → Reading}
    {f g : Field 2 → ℝ} (hb : Reads ρ π G a U D b f) (hc : Reads ρ π G a U E c g) :
    ⟪Light.Ultra.vector V Light.Wave.state,
      Magnetic.op V b (Magnetic.op V c (Light.Ultra.vector V Light.Wave.state))⟫_ℂ =
      ((∫ φ, f φ * g φ ∂μ.toMeasure : ℝ) : ℂ) := by
  have hrow : Tendsto (fun p : Index => ∑ w : Law.Words p, Law.mass p w *
      ((b p.1).wave p w * (c p.1).wave p w)) (mesh U) (𝓝 (∫ φ, f φ * g φ ∂μ.toMeasure)) := by
    refine mesh_of_rows (L := fun i => ∫ σ, (b i).value σ * (c i).value σ ∂ν.toMeasure)
      (fun i => Predict.table_mul_limit hν i (b i) (c i)) ?_
    have h := integral_mul_limit (fun i => reading_memLp hπ b i) (fun i => reading_memLp hπ c i)
      (limit_memLp hG hb.2.1 hb.2.2.1) (limit_memLp hG hc.2.1 hc.2.2.1) (fun i _ => (c i).le_one _)
      (fun _ => hb.2.2.1 _) hb.2.2.2 hc.2.2.2
    have hG' : ∫ ξ, f (G ξ) * g (G ξ) ∂ρ = ∫ φ, f φ * g φ ∂μ.toMeasure := by
      rw [← hG.map_eq]
      exact (integral_map hG.measurable.aemeasurable (((hb.2.1.mul hc.2.1).mono
        Scaling.Selection.Letter.Packet.Field.Plane.zeroRecord_le le_rfl).aestronglyMeasurable)).symm
    rw [← hG']
    refine h.congr fun i => ?_
    rw [← (hπ i).map_eq]
    exact (integral_map (hπ i).measurable.aemeasurable
      (((Magnetic.measurable_value (b i)).mul (Magnetic.measurable_value (c i))).aestronglyMeasurable)).symm
  simp only [Magnetic.op,Light.Ultra.operator_vector]
  refine tendsto_nhds_unique (Light.Ultra.inner_vector V _ _)
    (((Complex.continuous_ofReal.tendsto _).comp (hrow.mono_left hv)).congr fun p => ?_)
  rw [PiLp.inner_apply,Function.comp_apply,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hs : (Light.Wave.state.val p).ofLp w = ((√(Law.mass p w) : ℝ) : ℂ) := rfl
  have hc' : ((Light.Ultra.act (Reading.multiplier b) (Light.Ultra.act (Reading.multiplier c)
      Light.Wave.state)).val p).ofLp w =
      (((b p.1).wave p w * ((c p.1).wave p w * √(Law.mass p w)) : ℝ) : ℂ) := by
    change (Law.row (fun p => (b p.1).wave p) p (Law.row (fun p => (c p.1).wave p) p
      (Light.Wave.state.val p))).ofLp w = _
    rw [Law.row_apply,Law.row_apply,hs]
    push_cast
    ring
  rw [RCLike.inner_apply',hs,hc',Complex.conj_ofReal,← Complex.ofReal_mul]
  congr 1
  have hq := Real.mul_self_sqrt (UniqueCFT.Entropy.weight_nonneg
    (Scaling.Equator.Plane.data (Scaling.Equator.Plane.sample p.2.1)) w)
  linear_combination -((b p.1).wave p w * (c p.1).wave p w) * hq

theorem density_law {X Y : Set ℂ} (C : Codes μ X Y)
    (hν : IsFreeBoundaryState betaChi ν)
    (hπ : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure) (hG : MeasurePreserving G ρ μ.toMeasure)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    (s : Set (Code × (Fin 2 → Code))) (hs : MeasurableSet s)
    (hword : ∀ {F H : Code × Code → ℝ}, Measurable F → Measurable H → (∀ z, |F z| ≤ 1) →
      (∀ z, |H z| ≤ 1) → ∃ w : Word ρ π G a U C, w.F = F ∧ w.H = H)
    (ι : (C.chart s hs).space →ₗᵢ[ℂ] Light.Ultra.Space V Light.Wave.Layer)
    (hι : ∀ (w : Word ρ π G a U C) x, ι (w.act s hs x) = Magnetic.op V w.b (Magnetic.op V w.c (ι x)))
    {k : Code × (Fin 2 → Code) → ℝ}
    (hk₂ : MemLp (fun z => (k z : ℂ)) 2 (C.chart s hs).law)
    (hvac : ι (hk₂.toLp _) = Light.Ultra.vector V Light.Wave.state) :
    μ.toMeasure.map C.joint =
      (C.chart s hs).law.withDensity fun z => ENNReal.ofReal (k z ^ 2) := by
  have : IsProbabilityMeasure (μ.toMeasure.map C.joint) :=
    (Measure.isProbabilityMeasure_map_iff C.measurable_joint.aemeasurable).2 inferInstance
  refine ext_slots fun A B hA hB => ?_
  let T : Set (Code × (Fin 2 → Code)) := {z | (z.1,z.2 0) ∈ A ∧ (z.1,z.2 1) ∈ B}
  have hT : MeasurableSet T := (measurable_slot 0 hA).inter (measurable_slot 1 hB)
  have hT' : MeasurableSet (C.joint ⁻¹' T) := C.measurable_joint hT
  have hsq : Integrable (fun z => k z ^ 2) (C.chart s hs).law := by
    have h := hk₂.integrable_norm_pow (by norm_num)
    simpa only [Complex.norm_real,Real.norm_eq_abs,ENNReal.toReal_ofNat,Nat.cast_ofNat,sq_abs] using h
  obtain ⟨w,hF,hH⟩ := hword (measurable_mark hA) (measurable_mark hB) (mark_le A) (mark_le B)
  have hfun (z : Code × (Fin 2 → Code)) : w.F (z.1,z.2 0) * w.H (z.1,z.2 1) = T.indicator (fun _ => 1) z := by
    rw [hF,hH]
    by_cases h₁ : (z.1,z.2 0) ∈ A <;> by_cases h₂ : (z.1,z.2 1) ∈ B <;> simp [mark,T,h₁,h₂]
  have h₁ : ∫ φ, w.f φ * w.g φ ∂μ.toMeasure = μ.toMeasure.real (C.joint ⁻¹' T) := by
    rw [← integral_indicator_one hT']
    refine integral_congr_ae ?_
    filter_upwards [w.f_eq,w.g_eq] with φ hf hg
    rw [hf,hg]
    exact hfun (C.joint φ)
  have h₂ : ⟪hk₂.toLp _,w.act s hs (hk₂.toLp _)⟫_ℂ =
      ((∫ z in T, k z ^ 2 ∂(C.chart s hs).law : ℝ) : ℂ) := by
    rw [L2.inner_def,← integral_indicator hT,← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hk₂.coeFn_toLp,w.act_ae s hs (hk₂.toLp _)] with z hz hz'
    rw [hz',hz,RCLike.inner_apply',Complex.conj_ofReal,pairFun,hfun,← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1
    by_cases h : z ∈ T <;> simp [h,sq]
  have h₃ := state_pair hν hπ hG hv w.reads_b w.reads_c
  rw [← hvac,← hι,ι.inner_map_map,h₂,h₁] at h₃
  have h₄ := Complex.ofReal_injective h₃
  change (μ.toMeasure.map C.joint) T = ((C.chart s hs).law.withDensity _) T
  rw [Measure.map_apply C.measurable_joint hT,withDensity_apply _ hT,
    ← ofReal_integral_eq_lintegral_ofReal hsq.integrableOn (.of_forall fun _ => sq_nonneg _),h₄,
    ofReal_measureReal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
