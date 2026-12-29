module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! The two magnetic components have reflection-positive half-space
pairings at every weak limit. This uses the actual common lattice
predictor before any radial decomposition or choice of field unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Critical Scaling Filter MeasureTheory
open StatisticalMechanics NonGaussian
open Strong.Magnetic (info)
open Strong.Exterior (Cylinder)
open Selection.Letter.Packet.Field.Plane
open Selection.Meet.Restart.Tagged.Omit (internal spatial)
open scoped Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {μ : FieldLaw 2}
    {z : Spacing → Spacing} {a : ℕ → Spacing}

theorem mirror_preserving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ)) :
    MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have hc : Continuous zeroMirror := ((internal reflect.2).precomp ℝ).continuous.comp
    ((spatial reflect.1).precomp ℝ).continuous
  have hm : MeasurePreserving Sample.turn ν.toMeasure ν.toMeasure :=
    Stiffness.Markov.mirror_preserving Threshold.betaChi_pos (phase hν) 0 0
  refine ⟨hc.measurable,?_⟩
  suffices h : μ.map zeroMirror = μ from congrArg ProbabilityMeasure.toMeasure h
  refine tendsto_nhds_unique_of_eventuallyEq
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hl hc) hl (.of_forall fun n => ?_)
  let F := Strong.Mesh.field S z (a n)
  have hF : Measurable F := (lattice_scaled hS z (a n)).1
  have he : zeroMirror ∘ F = F ∘ Sample.turn :=
    funext fun σ => (Sample.mirror hS z (a n) σ).symm
  change (ν.map F).map zeroMirror = ν.map F
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hc.measurable hF,he,← Measure.map_map hF hm.measurable,hm.map_eq]

private theorem cylinder_positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ)) {X : Field 2 → ℝ}
    (hx : Cylinder future X) :
    0 ≤ ∫ ω, X ω * X (zeroMirror ω) ∂μ.toMeasure := by
  obtain ⟨ρ,hρ,π,G,r⟩ := exists_realization hS hl
  have hy := Sides.forward.mirror hx.measurable
  rw [← pull r.field (hx.memLp μ.toMeasure)
    (hx.memLp_comp μ.toMeasure Sample.measurable_mirror)]
  refine ge_of_tendsto' (pairing (r.square hx) (Sample.reflected r hS hx)) fun n => ?_
  have hA := hx.memLp_comp ν.toMeasure (r.measurable n)
  have hB := hx.memLp_comp ν.toMeasure (Sample.measurable_mirror.comp (r.measurable n))
  have he := Sides.forward.factor hν hS hx.measurable hy hA hB

  refine le_trans ?_ (pull_both (r.mesh n) face_le hA hB he).le
  have hh := (r.mesh n).quasiMeasurePreserving.ae (mirrored_prediction hν hS hA)
  refine integral_nonneg_of_ae ?_
  filter_upwards [hh] with ξ h
  exact (mul_self_nonneg _).trans_eq (congrArg (fun b => (ν.toMeasure[X ∘ Strong.Mesh.field S z (a n) | face]) (π n ξ) * b) h.symm)

theorem positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    {x : Lp ℝ 2 μ.toMeasure} (hx : AEStronglyMeasurable[info future] x μ.toMeasure) :
    0 ≤ ⟪x,Projection.pull (mirror_preserving hν hS hl) x⟫ := by
  let hθ := mirror_preserving hν hS hl
  let R := Projection.pull hθ
  let B := {u : Lp ℝ 2 μ.toMeasure | 0 ≤ ⟪u,R u⟫}
  have hb : IsClosed B := isClosed_le continuous_const (continuous_id.inner R.continuous)
  suffices x ∈ closure B from hb.closure_eq.le this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨F,hF,hd⟩ := Uniqueness.Rank.Radial.Wall.approximate hx hε
  refine ⟨Thermal.Bond.probe μ F,?_,hd⟩
  let y := Thermal.Bond.probe μ F
  have hy : ⇑y =ᵐ[μ.toMeasure] F := BoundedContinuousFunction.coeFn_toLp 2 μ.toMeasure ℝ F
  have hz : ⇑(R y) =ᵐ[μ.toMeasure] F ∘ zeroMirror :=
    (Lp.coeFn_compMeasurePreserving y hθ).trans (hθ.quasiMeasurePreserving.ae_eq_comp hy)
  change 0 ≤ ⟪y,R y⟫
  rw [L2.inner_def]
  refine (cylinder_positive hν hS hl hF).trans_eq (integral_congr_ae ?_)
  filter_upwards [hy,hz] with ω h k
  rw [Real.inner_apply,h,k]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
