module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Pulses
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Phase exchange gives full-word comparison for the actual heated law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.WightmanAxiom MeasureTheory NonGaussian
open Critical.Rotation (EnergyPoint)
open Critical.Vacuum (moment)
open Equator.Rigid (line spatial)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (magnetic_time_reversal realWindows_closure sector_windows_dense spectralLeg
  spectralLeg_dense spectralLeg_leg spectralLeg_ordered windowOf windowOf_compact windowOf_smooth)
open Equator.Projection (Inside phaseFactor windows)
open Equator.Projection.Inversion (TwoPoint region future)
open NonGaussian.Harmonic.Spectrum (Law)
open scoped ComplexConjugate

variable {S : LatticeFamily} {Q : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {η c C q : ℝ} {σ : Measure EnergyPoint}

/-- The exact axial power determines the ordered pair in any regular heated reconstruction. -/
theorem ordered_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : JointField 2 E (Fin 2)} (hS : IsRawField S) (hQ : Q ∈ family S)
    (hM : Reconstructs Q M W) (hw : A.Represents W) (hr : A.IsRegular) (ha : A.adjoint 0 = 0)
    (hq : 0 < q) (h₂ : q < 2)
    (hline : ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q)) :
    TwoPoint A (q/2) (line Q 1) := by
  apply Equator.Rigid.twoPoint hw hr ha hM.2.2.1 (Equator.Projection.intrinsic hM).1 _
    (by linarith only [hq]) (by linarith only [h₂])
  intro x y hxy
  rw [radial hS hQ hxy,hline _ (Collision.radius_pos (sub_ne_zero.mpr hxy)),
    Collision.powerKernel,show -2*(q/2) = -q by ring]

theorem comparison_of_exchange
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hQ : Q ∈ family S) (hM : Reconstructs Q M W) (h : Law (spatial Q) σ)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hline : ∀ r > (0:ℝ), line Q r = line Q 1 * r ^ (-q))
    (hex : ∀ w, JointField.IsLocalWord region w → ∀ f : RealTest, Inside future f →
      phaseFactor (q/2) * moment W (w ++ [(0,JointField.complexify f)]) =
        conj (phaseFactor (q/2)) * moment W ((0,JointField.complexify f)::w)) :
    Equator.Projection.Comparison W (q/2) (line Q 1) region region := by
  have hW := hM.2.2.2.1
  obtain ⟨H,hE,hI,hComplete,A,hr,ha,hl,hw⟩ := hW.vacuum
  let := hE
  let := hI
  let := hComplete
  have := h.locallyFinite
  have hmarg := energy_marginal hS hg hη hc hC hQ h
  have hcap := spectrum_capped hS hg hη hc hC hQ hy (fun r hr => le_of_eq (hline r hr))
  have hk := (Equator.Projection.intrinsic hM).1
  obtain ⟨V,hV⟩ := Reading.realize hM.2.2.1 hk (pair_difference hS hQ) h hw hr (ha 0) hmarg hq hcap
  have hm (f : RealTest) (hf : HasCompactSupport ⇑f) :
      MemLp (Reading.read (windowOf f)) 2 σ :=
    Reading.read_mem hM.2.2.1 hk (pair_difference hS hQ) h (windowOf_smooth f) (windowOf_compact hf)
  have hdense (D : Set (Point 2)) (hD : D.Nonempty) (ho : IsOpen D) :
      Dense (Submodule.span ℂ (windows (spectralLeg σ) D) : Set (Lp ℂ 2 σ)) := by
    obtain ⟨x,hx⟩ := hD
    exact sector_windows_dense V (spectralLeg σ) (spectralLeg_leg hV hm)
      (spectralLeg_dense hm (h.cone.mono fun _ hz => hz 0) hmarg hq hcap) hr ha hw hW (ho.mem_nhds hx)
  have ht := ordered_pair hS hQ hM hw hr (ha 0) hq h₂ hline
  have hs := Transfer.region_standard_of_ordered
    (fun _ _ => spectralLeg_ordered hV hm ht) hdense (realWindows_closure hV hm)
  let S₀ := Transfer.spectralSector hV hm (realWindows_closure hV hm region) hs
  obtain ⟨θ,hθ,htr⟩ := magnetic_time_reversal hM hr hw ha
  exact Transfer.comparison_of_future_trials S₀ ht hr hl ha hw (by linarith only [hq])
    hθ (Probe.trial_of_exchange hr ha hw hex) htr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
end
