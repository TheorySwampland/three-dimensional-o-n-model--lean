module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.WardEdge

/-! Modified from OSReconstruction, Chapter VI TestedWard
(ModularPhysics contributors, Apache-2.0). Full time-stage growth
supplies the domain of the time trace for each word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction OSReconstruction.OSIIChapterV OSReconstruction.OSIIChapterVI
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open scoped Topology Distributions Matrix.Norms.Operator LineDeriv

variable {N : ℕ+} {k : ℕ} {M : MomentFamily N} {A : OSIITimeContinuationStage 2 k}

theorem timeStage_positive (G : OSIIFullTimeStageVladimirovGrowthData A)
    (t : Fin k → ℝ) (ht : t ∈ section43TimeStrictPositiveRegion k) :
    osiiPositiveRealTimeEmbed t ∈ A.carrier := by
  rw [G.fullCarrier]
  exact (osiiPositiveRealTimeEmbed_mem_rightHalfPlane_iff t).mpr ht

theorem edge_hasFDerivAt
    (G : OSIIFullTimeStageVladimirovGrowthData A)
    (chi : SchwartzMap (Section43SpatialSpace 2 k) ℂ)
    (t : Fin k → ℝ) (ht : t ∈ section43TimeStrictPositiveRegion k) :
    HasFDerivAt (fun s => A.distribution (osiiPositiveRealTimeEmbed s) chi)
      (((fderiv ℂ (fun z => A.distribution z chi)
        (osiiPositiveRealTimeEmbed t)).restrictScalars ℝ).comp
          (realTimeEmbedCLM k)) t := by
  have hz := timeStage_positive G t ht
  exact (((A.weaklyHolomorphic chi _ hz).differentiableAt
    (A.carrier_open.mem_nhds hz)).hasFDerivAt.restrictScalars ℝ).comp t
      (realTimeEmbedCLM k).hasFDerivAt

theorem edge_fderiv_apply
    (G : OSIIFullTimeStageVladimirovGrowthData A)
    (chi : SchwartzMap (Section43SpatialSpace 2 k) ℂ) (j : Fin k)
    (t : Fin k → ℝ) (ht : t ∈ section43TimeStrictPositiveRegion k) :
    fderiv ℝ (fun s => A.distribution (osiiPositiveRealTimeEmbed s) chi) t
        (Pi.single j (1 : ℝ)) =
      timePairingPartial A chi j (osiiPositiveRealTimeEmbed t) := by
  rw [(edge_hasFDerivAt G chi t ht).fderiv]
  change fderiv ℂ (fun z => A.distribution z chi)
    (osiiPositiveRealTimeEmbed t) (realTimeEmbedCLM k (Pi.single j (1 : ℝ))) = _
  rw [realTimeEmbedCLM_single]
  rfl

/-- Time integration by parts on the positive chamber. -/
theorem edge_integrate_parts
    (G : OSIIFullTimeStageVladimirovGrowthData A)
    (chi : SchwartzMap (Section43SpatialSpace 2 k) ℂ) (j : Fin k)
    (phi : SchwartzMap (Fin k → ℝ) ℂ)
    (hphi : SCV.SupportsInOpen (phi : (Fin k → ℝ) → ℂ)
      (section43TimeStrictPositiveRegion k)) :
    (∫ t, A.distribution (osiiPositiveRealTimeEmbed t) chi *
        (∂_{(Pi.single j (1 : ℝ) : Fin k → ℝ)} phi) t) =
      -(∫ t, timePairingPartial A chi j (osiiPositiveRealTimeEmbed t) * phi t) := by
  let f := fun t => A.distribution (osiiPositiveRealTimeEmbed t) chi
  let v : Fin k → ℝ := Pi.single j 1
  have hfc : ContinuousOn f (section43TimeStrictPositiveRegion k) :=
    (A.weaklyHolomorphic chi).continuousOn.comp
      continuous_osiiPositiveRealTimeEmbed.continuousOn
      (fun t ht => timeStage_positive G t ht)
  have hdc : ContinuousOn
      (fun t => timePairingPartial A chi j (osiiPositiveRealTimeEmbed t))
      (section43TimeStrictPositiveRegion k) :=
    (differentiableOn_timePairingPartial A chi j).continuousOn.comp
      continuous_osiiPositiveRealTimeEmbed.continuousOn
      (fun t ht => timeStage_positive G t ht)
  have heq : (fun t => fderiv ℝ f t v * phi t) =
      (fun t => timePairingPartial A chi j (osiiPositiveRealTimeEmbed t) * phi t) := by
    funext t
    by_cases ht : t ∈ tsupport (phi : (Fin k → ℝ) → ℂ)
    · rw [edge_fderiv_apply G chi j t (hphi.2 ht)]
    · simp [image_eq_zero_of_notMem_tsupport ht]
  have hdphi : SCV.SupportsInOpen
      ((∂_{v} phi : SchwartzMap (Fin k → ℝ) ℂ) :
        (Fin k → ℝ) → ℂ) (section43TimeStrictPositiveRegion k) :=
    ⟨hphi.1.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (SchwartzMap.tsupport_lineDerivOp_subset v phi),
      (SchwartzMap.tsupport_lineDerivOp_subset v phi).trans hphi.2⟩
  have hf'g : Integrable (fun t => fderiv ℝ f t v * phi t) := by
    rw [heq]
    exact SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen
      (isOpen_section43TimeStrictPositiveRegion k) hdc hphi
  have hfg' : Integrable (fun t => f t * fderiv ℝ phi t v) :=
    SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen
      (isOpen_section43TimeStrictPositiveRegion k) hfc hdphi
  have hfg : Integrable (fun t => f t * phi t) :=
    SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen
      (isOpen_section43TimeStrictPositiveRegion k) hfc hphi
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
    (fun t ht => (edge_hasFDerivAt G chi t (hphi.2 ht)).differentiableAt)
    (fun t _ => phi.differentiableAt)
  simpa only [heq, SchwartzMap.lineDerivOp_apply_eq_fderiv] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
