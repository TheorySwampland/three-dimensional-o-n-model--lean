module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Plate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Average
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Concentrate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Slab
import UniqueCFT.Conformal.Domain.PlaneBoundaryDamping
import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-! Removing the time smearing on both sides gives a sharp insertion
between two heat intervals. The vector obtained is a joint test vector
with a known kernel on the spectral cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Rigid.Special.Axis Rigid.Special.Axis.Margin Rigid.Special.Axis.Probe
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open UniqueCFT.GNS.Spectrum.Wick (packetTest packetTest_motion exists_damped)
open scoped Topology

theorem slab_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Continuous f) :
    Tendsto (fun n => ∫ t : ℝ, slabTime n t • f t) atTop (𝓝 (f 0)) := by
  have h := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure ℝ)) timeBump_shrinks (hf.comp continuous_neg) 0
  simpa only [convolution_def,ContinuousLinearMap.lsmul_apply,Function.comp_apply,zero_sub,neg_neg,
    neg_zero,slabTime,timeWindow] using h

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)}

local notation "C" => Margin.clock r hν hS ha hl hn hu hv ht he
local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he
local notation "iℂ" => Complex.I

include hp hQ in
/-- The field between two strictly positive heat intervals. -/
theorem insert_between (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i) (hw : A.Represents W)
    (T : Traces hM.1) (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Letter, Tendsto (fun n => T.product H n w (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Letter.entry))))) (b : Mark hM.1) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {F : space Q →L[ℂ] space Q}
    (hF : ∀ x, Tendsto (fun n => b.op (level_pos n) (C (d*iℂ) x)) atTop (𝓝 (F x)))
    {m : ℕ} (l : Fin m → Fin 2) (ψ : Test 2 m) :
    C (c*iℂ) (F (I (joint hr had hw l ψ))) =
      I (joint hr had hw (Fin.cons b.color l : Fin (m+1) → Fin 2) (packetTest b.plate 0 0 c d ψ)) := by
  let L := I.toContinuousLinearMap.comp (joint hr had hw (Fin.cons b.color l : Fin (m+1) → Fin 2))
  let x := I (joint hr had hw l ψ)
  have ht' : Continuous (fun t => L (packetTest b.plate 0 t c d ψ)) :=
    L.continuous.comp (continuous_iff_continuousAt.mpr fun _ =>
      packetTest_motion b.plate ψ continuousAt_const continuousAt_id continuousAt_const
        continuousAt_const hc hd)
  have h₁ := (C (c*iℂ)).continuous.tendsto _ |>.comp
    ((H).moving_average (tendsto_const_nhds (x := F)) (tendsto_const_nhds (x := x)))
  refine tendsto_nhds_unique (h₁.congr fun n => ?_) (slab_tendsto ht')
  let e := b.retime (slab_smooth_time n) (slab_compact_time n)
  obtain ⟨q,-,hq,-,-⟩ := exists_damped ψ
  have hx : C (d*iℂ) x = I (joint hr had hw l (q d)) :=
    clock_joint H hr had hw hM.2.2.2.1 T I hI l hd fun p hp => hq _ hd _ (Momenta.positive hp)
  obtain ⟨w,hw',hL⟩ := e.packet_average hc hd ψ (q d)
    (fun p hp => hq _ hd _ (Momenta.positive hp)) L
  refine Eq.trans ?_ hL
  refine Eq.trans (congrArg (C (c*iℂ))
    (heated_joint r hν hS ha hl hn hu hv ht he hp hQ hM hr had hw T I hI e hd hF l (q d) hx)) ?_
  exact clock_joint H hr had hw hM.2.2.2.1 T I hI _ hc hw'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
