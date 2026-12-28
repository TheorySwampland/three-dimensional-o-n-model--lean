module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Field
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Mesh
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Dyadic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Visit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh

/-! A recovered magnetic law can be realized on the original dyadic
mesh. The exponent used to round the spacings belongs only to the
specified cluster law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical NonGaussian Filter MeasureTheory
open Equator Equator.Orbit
open scoped Topology

variable {ν : State} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest} {Q : FieldLaw 2}

theorem Recovers.dyadic (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) :
    ∃ v : ℕ → ℕ, Tendsto v atTop atTop ∧
      HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f) (Harmonic.Magnetic.mesh (v i))) Q := by
  obtain ⟨Δ,e,hd⟩ := h.detected hν hf hQ
  obtain ⟨t,ht,hY⟩ := ((probe_trajectory hν hS hf).mem Q).mp hQ
  have hl := Real.log_pos (one_lt_two : (1:ℝ) < 2)
  obtain ⟨v,hv,hw⟩ := Selection.Speed.exists_preceding 0 hl ht
  refine ⟨v,hv,Selection.probe_limit_of_tendsto hν hS hf (Harmonic.Magnetic.vanishing hv) ?_⟩
  intro V hV
  let Y := law ν S (probeUnit ν S f)
  have hU : Y ⁻¹' V ∈ atBot ⊓ comap Y (𝓝 Q) := mem_inf_of_right (preimage_mem_comap hV)
  have hu := fixed_window hν hS hf ht hY (h.scales hν hf hQ hd) hU (Real.log 2) zero_lt_one
  apply mem_map.mpr
  filter_upwards [hw,hu] with i hi hi'
  have hd' : |Selection.Speed.time 0 (Real.log 2) (v i) - t i| ≤ Real.log 2 :=
    abs_le.mpr ⟨by linarith only [hi.2], by linarith only [hi.1,hl]⟩
  have hhit := (hi' _ hd').1
  rw [add_sub_cancel] at hhit
  change Y (Harmonic.Magnetic.mesh (v i)) ∈ V
  rw [← Equator.Global.dyadic]
  exact hhit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
