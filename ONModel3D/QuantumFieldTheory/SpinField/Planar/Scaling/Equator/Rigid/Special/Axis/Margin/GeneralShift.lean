module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SpacetimeShift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.TimePhase
import Mathlib.MeasureTheory.Group.Integral

/-! Time translation multiplies the reading by a unit phase and leaves its first moment unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open MeasureTheory NonzeroQFT Vacuum
open Critical.Rotation (EnergyPoint)
open UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Sector
open UniqueCFT.Geometry.Cone (vertical)

theorem read_time_translate (w : Turn.Event → ℝ) (a : ℝ) (z : EnergyPoint) :
    Reading.read (fun p => w (p - (a,0))) z = timePhaseSymbol a z * Reading.read w z := by
  have he : Boost.wave (Turn.origin ((a,0) : Turn.Event) z) = timePhaseSymbol a z := by
    simp [Turn.origin, Boost.wave, timePhaseSymbol, Complex.ofReal_mul, mul_assoc]
  simpa only [Reading.read, Reading.source, he] using spacetime_transform_translate w (a,0) z

variable {σ : Measure EnergyPoint} [SigmaFinite σ] {w : Turn.Event → ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {u : Lp ℂ 2 σ} {T a : ℝ}

theorem general_shifted (K : Kinematics G) (H : Shift G) (hB : Boost.Transports G J)
    (hs : ∀ t > (0 : ℝ), ∀ θ, StandardAt (G.net.alg (wedge t 0 θ)) G.vacuum)
    (hσ : ∀ᵐ z ∂σ, z ∈ coordinateSpectralCone)
    (hT : 0 < T) (hl : J (timePhase a u) ∈ network G (cone (vertical T)))
    (hw : Integrable w) (hc : HasCompactSupport w) (hu : ⇑u =ᵐ[σ] Reading.read w)
    (hx : Integrable (Reading.read w) σ)
    (hx' : ∀ k : ℕ, Integrable (fun z => z.1 ^ k * ‖Reading.read w z‖) σ) :
    Constants (network G) (J (timePhase a u)) ∧
      Supports (network G) (J (timePhase a u)) T (∫ z, z.1 * ‖Reading.read w z‖ ^ 2 ∂σ) := by
  let W (p : Turn.Event) := w (p - (a,0))
  let : (volume : Measure Turn.Event).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hW : Integrable W :=
    (measurePreserving_sub_right (volume : Measure Turn.Event) (a,0)).integrable_comp_of_integrable hw
  have hK : HasCompactSupport W := by
    change IsCompact (tsupport W)
    rw [show tsupport W = (fun p => p + (a,0)) '' tsupport w from spacetime_translate_support w (a,0)]
    exact hc.image (continuous_id.add continuous_const)
  have hphase : Continuous (timePhaseSymbol a) := by
    unfold timePhaseSymbol
    fun_prop
  have he (z : EnergyPoint) : Reading.read W z = timePhaseSymbol a z * Reading.read w z :=
    read_time_translate w a z
  have hn (z : EnergyPoint) : ‖Reading.read W z‖ = ‖Reading.read w z‖ := by
    rw [he, norm_mul, norm_timePhaseSymbol, one_mul]
  have hX : Integrable (Reading.read W) σ := by
    refine hx.norm.mono' ((hphase.aestronglyMeasurable.mul hx.aestronglyMeasurable).congr
      (.of_forall fun z => (he z).symm)) (.of_forall fun z => (hn z).le)
  have hX' (k : ℕ) : Integrable (fun z => z.1 ^ k * ‖Reading.read W z‖) σ := by
    simpa only [hn] using hx' k
  have hU : ⇑(timePhase a u) =ᵐ[σ] Reading.read W := by
    filter_upwards [timePhase_apply a u,hu] with z hz hzu
    exact hz.trans ((congrArg (timePhaseSymbol a z * ·) hzu).trans (he z).symm)
  simpa only [hn] using general_window K H hB hs hσ hT hl hW hK hU hX hX'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
