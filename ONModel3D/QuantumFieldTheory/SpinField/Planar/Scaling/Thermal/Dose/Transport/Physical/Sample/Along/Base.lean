module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Time.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Polarization
public import MaximalCorrelation.Shift

/-! Actual plane forecasts of local square-integrable readings. Their
norms and mixed matrix coefficients are unnormalized lattice integrals. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along

noncomputable section

open Filter MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Planar.Recovery.Plane.Cone hiding reflect
open Planar.Recovery.Plane.Sheet.Mirror (half mean reflection reflected_square)
open Planar.Recovery.Plane.Sheet.Mirror.Time (project cross_inner future_project)
open Equator.Loop.Time.Light.Plane (Whole forward)
open Stiffness.Markov (upper lower level mirror reindex)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)
open Stress.Fixed.Construction.Transfer (reflect)
open scoped Topology InnerProductSpace ComplexConjugate

local notation "Ω" => SpinConfiguration 2

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    {X Y : Ω → ℝ} {A : Set Site}

theorem complex_mem (hX : IsLocalL2 ν.toMeasure A X) :
    MemLp (fun σ => (X σ : ℂ)) 2 ν.toMeasure :=
  hX.memLp.continuousLinearMap_comp Complex.ofRealCLM

def lift (hX : IsLocalL2 ν.toMeasure A X) : Lp ℂ 2 ν.toMeasure :=
  (complex_mem hX).toLp _

def plate (hX : IsLocalL2 ν.toMeasure A X) : Whole ν := project (lift hX)

theorem lift_ae (hX : IsLocalL2 ν.toMeasure A X) :
    ⇑(lift hX) =ᵐ[ν.toMeasure] fun σ => (X σ : ℂ) :=
  (complex_mem hX).coeFn_toLp

theorem measurable_local (hX : IsLocalL2 ν.toMeasure A X) :
    Measurable[observed 2 A] (fun σ => (X σ : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp (measurable_observed hX.measurable hX.dependsOn)

theorem lift_mem (hX : IsLocalL2 ν.toMeasure A X) :
    lift hX ∈ lpMeas ℂ ℂ (observed 2 A) 2 ν.toMeasure :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨_,(measurable_local hX).stronglyMeasurable,lift_ae hX⟩

include hν in
theorem plate_norm {b : Bool} (hX : IsLocalL2 ν.toMeasure (half (!b) 0 0) X) :
    ‖plate hX‖^2 = reflect (Normal.axis 0) ν.toMeasure 0 X X := by
  have hm : ⇑(plate hX).val =ᵐ[ν.toMeasure] mean ν 0 0 (fun σ => (X σ : ℂ)) :=
    (complex_mem hX).condExpL2_ae_eq_condExp (𝕜 := ℂ) Planar.Recovery.Plane.face_le
  have he : (reflect (Normal.axis 0) ν.toMeasure 0 X X : ℂ) =
      ∫ σ, (X σ:ℂ) * conj (X (reflection 0 0 σ):ℂ) ∂ν.toMeasure := by
    rw [reflect,Normal.axis_mirror,← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [Complex.ofReal_mul,Complex.conj_ofReal]
    rfl
  rw [reflected_square hν (b := b) (j := 0) (m := 0) (complex_mem hX)
    (measurable_local hX),Complex.ofReal_inj] at he
  rw [he]
  change ‖(plate hX).val‖^2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def,← integral_re]
  · refine integral_congr_ae ?_
    filter_upwards [hm] with σ hσ
    rw [hσ,inner_self_eq_norm_sq]
  · exact L2.integrable_inner _ _

private theorem on_right {Y : Ω → ℝ} (hY : IsLocalL2 ν.toMeasure (upper 0 0) Y)
    {w : Site} (hw : 0 ≤ w 0) :
    bulkTranslate hν w (lift hY) ∈ lpMeas ℂ ℂ (observed 2 (upper 0 0)) 2 ν.toMeasure := by
  have hp := Bond.shift_preserves hν w
  have hm : Measurable[observed 2 (upper 0 0)]
      (fun σ => (Y (shift w σ):ℂ)) := by
    apply Complex.continuous_ofReal.measurable.comp
    apply measurable_observed (hY.measurable.comp hp.measurable)
    intro σ τ h
    apply hY.dependsOn
    intro z hz
    apply h (w+z)
    exact add_nonneg hw (show 0 ≤ z 0 from hz)
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm.stronglyMeasurable,
    (bulkTranslate_ae hν w _).trans (hp.quasiMeasurePreserving.ae_eq_comp (lift_ae hY))⟩

include hν in
theorem plate_pair (hX : IsLocalL2 ν.toMeasure (lower 0 0) X)
    (hY : IsLocalL2 ν.toMeasure (upper 0 0) Y) (j : Fin 2) (k : ℤ) (m : ℕ) :
    (∫ σ, X σ * QFTInfra.LatticeMaximalCorrelation.shift
      (Pi.single j.succ (2*k) + Pi.single 0 m) Y σ ∂ν.toMeasure) =
      (⟪plate hX,move hν j k ((forward hν ^ m) (plate hY))⟫_ℂ).re := by
  let w : Site := Pi.single j.succ (2*k) + Pi.single 0 m
  have hw : 0 ≤ w 0 := by simp [w]
  have hv : move hν j k ((forward hν ^ m) (plate hY)) =
      project (bulkTranslate hν w (lift hY)) := by
    rw [plate,← future_project hν m (lift_mem hY),move,project,spatial_project,
      ← bulkTranslate_time,bulkTranslate_add]
    rfl
  rw [hv,plate,project,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [← cross_inner hν (lift_mem hX) (on_right hν hY hw),L2.inner_def]
  have he : (∫ σ, ⟪lift hX σ,bulkTranslate hν w (lift hY) σ⟫_ℂ ∂ν.toMeasure) =
      ↑(∫ σ, X σ * QFTInfra.LatticeMaximalCorrelation.shift w Y σ ∂ν.toMeasure) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [lift_ae hX,(bulkTranslate_ae hν w _).trans
      ((Bond.shift_preserves hν w).quasiMeasurePreserving.ae_eq_comp (lift_ae hY))] with σ hx hy
    rw [hx,hy,RCLike.inner_apply',starRingEnd_apply,Complex.ofReal_mul]
    simp only [Complex.star_def,Complex.conj_ofReal]
    rfl
  rw [he,Complex.ofReal_re]

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along
