module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Time.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Dense
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Radial.Bound

/-! The physical stress on a thermal realization gives the required local scalar reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave

open Critical Filter MeasureTheory QFTInfra.Foundation
open Root.Gaussian (Design)
open Root.Gaussian.Design (fraction fraction_pos fraction_le fraction_succ fraction_bound)
open Entry (block scale count_one)
open Stress.Shear.Net (Space)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Divergence
open Equator.Rigid.Special.Axis.Divergence.Field
  (Covariant point spatial point_move future_of_local complexify_inner complexify_mirror timeFlip
    timeFlip_point timeSign)
open Equator.Rigid.Special.Axis.Divergence.Slice (complexify complexify_ae complexify_norm)
open Equator.Rigid.Special.Axis.Divergence.Local (cool cool_bound)
open Equator.Rigid.Special.Axis.Divergence.Radial (Plane Shifts)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Carrier (Realizes mirror_preserving)
open Surface.Lift (Cut)
open scoped Topology InnerProductSpace Matrix

variable {S : LatticeFamily} {Q : FieldLaw 2} {d : Design}

variable {M : MomentFamily 2} {hm : RepresentsMoments Q M} {T : Probe.Traces hm}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {B : Cut → E →L[ℂ] E} {G : UniqueCFT.Modular.Inclusion.Ground E}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] E} {V : Critical.Rotation.Plane → E →L[ℂ] E}
    {hS : IsRawField S} {hQ : Q ∈ family S}
    (A : Cost S Q d) (R : Realizes hS hQ T C G.vacuum B J V)

open Equator.Loop.Time.Light.Plane (rectangle)

open Equator.Rigid.Special.Axis.Divergence.Local
  (products Dominated spread times Gevrey order placed lifted_vanish)
open Equator.Rigid.Special.Axis.Divergence.Radial (translate raised translate_moves)
open Equator.Rigid.Special.Axis.Turn (Event)
open Stress.Fixed
open scoped Topology ContDiff ComplexConjugate

open Critical.Rotation (EnergyPoint)
open Equator.Rigid.Special.Axis.Divergence.Field
  (divergence_eq point_time point_side oneForm)
open Equator.Rigid.Special.Axis.Margin (location)
open NonGaussian.Harmonic.Spectrum (Law)
open UniqueCFT.Geometry.Wedge (ofSpaceTime)
open Equator.Rigid.Special.Axis.Divergence.Radial (cell cell_move spread_closed lower location_add location_lower)
open Equator.Rigid.Special.Axis.Vacuum (network)

include A R

theorem local_reading (a : Layout G C V B) (hw : Radial.Form C V (flux J d)) :
    Time.Local G (flux J d) := by
  intro σ hσ I hJ c hcap O ho f e v hf hc hv hs
  have : SFinite σ := Radial.law_sfinite hσ
  have hh : Continuous (location 0) := by
    unfold location ofSpaceTime
    fun_prop
  obtain ⟨δ,hδ,he'⟩ := hc.isCompact.exists_thickening_subset_open (ho.preimage hh) hs
  let ε (l : ℕ) := δ/3 * (1 / ((l:ℝ) + 1))
  have hε (l : ℕ) : 0 < ε l := by unfold ε; positivity
  have hε' (l : ℕ) : 3 * ε l ≤ δ := by
    have h : 1 / ((l:ℝ) + 1) ≤ 1 := one_div_le_one_div_of_le one_pos
      (le_add_of_nonneg_left (Nat.cast_nonneg l)) |>.trans_eq (by norm_num)
    have := mul_le_mul_of_nonneg_left h hδ.le
    unfold ε
    linarith
  have htε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ/3)
  choose φ hφ hφc hφs h₀ h₁ M hM hg using fun l => Radial.exists_bump (hε l)
  have hC := R.wick.clock
  have hR := R.shifts
  refine Radial.spread_dense hw hC hR hσ I hJ (by norm_num : (0:ℝ) < 6) hcap (network G O) hf hc e hv
    φ hφ hφc h₀ h₁ htε hφs fun l u hu' => ?_
  have hlocal := flux_cell A R a hw hσ I hJ
    (hε l) (hφ l) (hφc l) (hφs l) (hM l) (hg l) e hu'
  refine spread_closed (translate_moves hC hR) hf.continuous hc _ fun y hy =>
    a.network_move (fun x hx => ?_) hlocal
  have hx' : ‖lower x‖ < 3 * ε l := mem_ball_zero_iff.mp hx
  rw [← location_lower x,← location_add]
  apply he'
  refine Metric.mem_thickening_iff.mpr ⟨y,hy,?_⟩
  rw [dist_eq_norm,add_sub_cancel_right]
  exact hx'.trans_le (hε' l)

theorem reading (a : Layout G C V B) (L : Spacetime G) (P : Reflection Q) {D : ℝ}
    (hD : 0 < D) (he : Plate.Euclidean Q (d.limitTensor S Q))
    (h : Plate.Estimate P (d.limitTensor S Q) D) (hb : Bounds P (d.limitTensor S Q) (192 * D)) :
    Ambient.Reading hb :=
  let hw := form A R h hD he
  Time.reading L hb R.wick.clock R.shifts hw (spherical A R) (fun _ hs => norm_eq A R hb hs)
    (local_reading A R a hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Wave
end
