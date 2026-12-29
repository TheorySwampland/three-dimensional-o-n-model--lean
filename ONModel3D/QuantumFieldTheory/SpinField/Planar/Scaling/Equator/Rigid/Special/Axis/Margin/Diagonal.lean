module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SpectralSector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.GeneralShift
public import UniqueCFT.Conformal.Diamond.Geometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A spectral vector with an integrable representative determines a continuous scalar kernel. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical MeasureTheory QFTInfra.Foundation
open Critical.Rotation (EnergyPoint)
open scoped ComplexConjugate InnerProductSpace

variable {σ : Measure EnergyPoint} {x : Lp ℂ 2 σ}

def diagonalKernel (x : Lp ℂ 2 σ) (y : Point 2) : ℂ :=
  ∫ z, conj (x z) * Boost.wave (Turn.origin (Reading.event y) z) ∂σ

theorem continuous_diagonalKernel (hx : Integrable (fun z => x z) σ) :
    Continuous (diagonalKernel x) := by
  unfold diagonalKernel
  refine continuous_of_dominated ?_ ?_ hx.norm ?_
  · intro y
    have hWave : Continuous Boost.wave := by unfold Boost.wave; fun_prop
    exact (Complex.continuous_conj.comp_aestronglyMeasurable hx.aestronglyMeasurable).mul
      ((hWave.comp (continuous_origin_frequency (Reading.event y))).aestronglyMeasurable)
  · intro y
    exact .of_forall fun z => by rw [norm_mul, Complex.norm_conj, Boost.unit, mul_one]
  · refine .of_forall fun z => ?_
    unfold Boost.wave Turn.origin
    fun_prop

variable [SigmaFinite σ]

private theorem diagonalKernel_pair (hx : Integrable (fun z => x z) σ)
    {w : Turn.Event → ℝ} (hw : Integrable w) {u : Lp ℂ 2 σ}
    (hu : ⇑u =ᵐ[σ] Reading.read w) :
    ⟪x,u⟫_ℂ = ∫ y : Point 2, (w (Reading.event y) : ℂ) * diagonalKernel x y := by
  let H (p : Boost.Sample) := Boost.amplitude (⇑x) w p * Boost.wave (Boost.initial p)
  have hH : Integrable H (σ.prod volume) :=
    Boost.wave_integrable (Boost.amplitude_integrable hx hw) Boost.measurable_initial
  calc
    _ = ∫ z, conj (x z) * Reading.read w z ∂σ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hu] with z hz
      rw [hz, RCLike.inner_apply, mul_comm]
    _ = ∫ z, (∫ p : Turn.Event, H (z,p)) ∂σ := by
      refine integral_congr_ae (.of_forall fun z => ?_)
      dsimp only
      rw [Reading.read, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun p => by
        simp only [H, Boost.amplitude, Boost.initial, Reading.source, mul_assoc])
    _ = ∫ p : Turn.Event, ∫ z, H (z,p) ∂σ := integral_integral_swap hH
    _ = ∫ p : Turn.Event, (w p : ℂ) * ∫ z, conj (x z) * Boost.wave (Turn.origin p z) ∂σ := by
      refine integral_congr_ae (.of_forall fun p => ?_)
      dsimp only
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun z => by
        dsimp only [H, Boost.amplitude, Boost.initial]
        ring)
    _ = _ := (Reading.event_preserving.integral_comp
      Reading.event.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun p => (w p : ℂ) * ∫ z, conj (x z) * Boost.wave (Turn.origin p z) ∂σ)).symm

theorem diagonalKernel_read (hx : Integrable (fun z => x z) σ)
    {F : RealTest} (hF : HasCompactSupport ⇑F)
    (hm : MemLp (Reading.read (windowOf F)) 2 σ) :
    ⟪x,spectralLeg σ F⟫_ℂ = ∫ y, (F y : ℂ) * diagonalKernel x y := by
  have hw : Integrable (windowOf F) :=
    (windowOf_smooth F).continuous.integrable_of_hasCompactSupport (windowOf_compact hF)
  refine (diagonalKernel_pair hx hw (spectralLeg_apply hm)).trans ?_
  exact integral_congr_ae (.of_forall fun y => by
    simp only [windowOf, Function.comp_apply, Reading.event.symm_apply_apply])

theorem diagonalKernel_shift (hx : Integrable (fun z => x z) σ)
    {F : RealTest} (hF : HasCompactSupport ⇑F)
    (hm : MemLp (Reading.read (windowOf F)) 2 σ) (s : ℝ) :
    ⟪x,timePhase s (spectralLeg σ F)⟫_ℂ =
      ∫ y, (F (y - s • UniqueCFT.Diamond.time) : ℂ) * diagonalKernel x y := by
  let w := windowOf F
  let w' (p : Turn.Event) := w (p - (s,0))
  let : (volume : Measure Turn.Event).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hw : Integrable w :=
    (windowOf_smooth F).continuous.integrable_of_hasCompactSupport (windowOf_compact hF)
  have hw' : Integrable w' :=
    (measurePreserving_sub_right (volume : Measure Turn.Event) (s,0)).integrable_comp_of_integrable hw
  have hu : ⇑(timePhase s (spectralLeg σ F)) =ᵐ[σ] Reading.read w' := by
    filter_upwards [timePhase_apply s (spectralLeg σ F),spectralLeg_apply hm] with z hz hFz
    exact hz.trans ((congrArg (timePhaseSymbol s z * ·) hFz).trans (read_time_translate w s z).symm)
  have ht : Reading.event UniqueCFT.Diamond.time = (1,0) := by
    refine Prod.ext UniqueCFT.Diamond.time_zero ?_
    ext i
    fin_cases i <;> rfl
  refine (diagonalKernel_pair hx hw' hu).trans ?_
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only [w',w,windowOf,Function.comp_apply]
  have he : Reading.event y - (s,0) = Reading.event (y - s • UniqueCFT.Diamond.time) := by
    rw [map_sub, map_smul, ht]
    simp
  rw [he, Reading.event.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
