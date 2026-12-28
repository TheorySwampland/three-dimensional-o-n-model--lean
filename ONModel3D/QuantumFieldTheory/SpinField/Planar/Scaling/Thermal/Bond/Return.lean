module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Return.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Return.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! At each recovered magnetic cluster strict negativity excludes
survival of the charge-two reading. A uniform twist bound supplies
this negativity simultaneously for every cluster. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open FirstZero.Return (Tail)
open FirstZero.Orbit (Cycle change SelectedAt homogeneous_priced)
open NonGaussian.Harmonic.Magnetic (mesh)
open Crossing (Spectrum)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {Δ e : ℝ} {μ : Spectrum} {u : ℕ → ℕ} {q : Cycle}
    {hup : ∀ i, 0 < u i}

/-- A single realizing tail gives all the physical returns used by
the charge argument. No mixing assumption on its shift orbit is needed. -/
theorem Recovers.selected (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (d : Radial Q Δ μ) (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (mesh (u i))) Q)
    (hs : Scales Q Δ) (hU : (q.main.val : Filter ℕ) ≤ map u atTop)
    (hn : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ g : Fin 4 → RealTest, IsQuartet g →
      fourthCumulant Q e g < 0) :
    SelectedAt ν S (adjust d.chargeUnit (probeUnit ν S f)) (change d.chargeUnit Q)
      (price Δ hu) q := by
  have hQ : Q ∈ clusterLaws ν S f := ⟨_,Harmonic.Magnetic.vanishing hu,hl.1⟩
  obtain ⟨hi,ho⟩ := returns hν hS hf hu hl hs (q := q) hU d.chargeUnit
  refine ⟨⟨snapshot hν hS hf hu hl hU d.chargeUnit,h.charge_control hν hf d hu hl.1,
    hU,fun {_ _} hx => (d.charge_reading hν hS hf hQ hx).symm,
    d.charge_one hν hS hf hQ⟩,?_,hi,ho,homogeneous_priced Δ q.radial_pos,
    homogeneous_priced Δ ((eventually_gt_atTop 0).filter_mono q.far_le),?_⟩
  · intro i hi g hg
    rw [change,fourthCumulant_map_smul]
    exact mul_neg_of_pos_of_neg (pow_pos d.chargeUnit.property _) (hn i hi g hg)
  exact tendsto_rpow_neg_atTop (by linarith only [d.lower] : 0 < 2*Δ) |>.congr fun r => by
    change _ = r^(-2*Δ)
    rw [neg_mul]

theorem Recovers.double_of_negative (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f)
    (hn : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ g : Fin 4 → RealTest, IsQuartet g →
      fourthCumulant Q e g < 0) : DoubleCollision Q := by
  obtain ⟨Δ,e,hd⟩ := h.detected hν hf hQ
  have hs := h.scales hν hf hQ hd
  obtain ⟨_,_,⟨d⟩,_⟩ := hd
  obtain ⟨u,hu,hl⟩ := h.dyadic hν hf hQ
  let U : Tail := ⟨Ultrafilter.of (map u atTop), (Ultrafilter.of_le _).trans hu⟩
  let q : Cycle := ⟨U,U,U⟩
  have hU : (q.main.val : Filter ℕ) ≤ map u atTop := Ultrafilter.of_le _
  have hc := (h.selected hν hf d hu hl hs (q := q) hU hn).double (h.charge_box hν hf d hu hl.1)
  have he : (change d.chargeUnit Q).map (fun ω => d.chargeUnit.val⁻¹ • ω) = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [change,ProbabilityMeasure.toMeasure_map,
      Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable,
      Function.comp_def,inv_smul_smul₀ d.chargeUnit.property.ne',Measure.map_id']
  exact he ▸ double_smul hc d.chargeUnit.val⁻¹

theorem Recovers.double (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) (hQ : Q ∈ clusterLaws ν S f) :
    DoubleCollision Q :=
  h.double_of_negative hν hf hQ (h.negative hν hf ht hQ)

theorem Recovers.joint_of_twist (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) (hu : StrictMono u)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q) :
    ∃ Δ e : ℝ, Detected Q Δ e ∧ 1/2 < Δ ∧ Δ ≤ 3/4 ∧ 2*Δ < e ∧
      e + 1/1000 < min (4*Δ) (11/4) ∧ Unit.Scale ν u e ∧ Ratio (Unit.T ν) u (3-e) :=
  h.joint_strict hν hf hu hc (h.double hν hf ht ⟨_,vanishing_reciprocal hu hup,hc.1⟩)

theorem Recovers.power_of_twist (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) :
    ∃ η c C : ℝ, 0 < η ∧ η ≤ 1/1000 ∧ 0 < c ∧ 0 < C ∧ ∀ r R : ℕ, 0 < r → r ≤ R →
      c * ((R : ℝ) / r) ^ η * (b ν S f r / b ν S f R)^2 ≤ Unit.p ν r / Unit.p ν R ∧
      Unit.p ν r / Unit.p ν R ≤ C * ((r : ℝ) / R) ^ η * (b ν S f r / b ν S f R)^4 :=
  h.relative_power hν hf fun _ => h.double hν hf ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
