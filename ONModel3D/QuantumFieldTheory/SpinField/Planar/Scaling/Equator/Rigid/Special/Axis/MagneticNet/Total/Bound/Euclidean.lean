module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bound.Euclidean.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Bound.Translate

/-! The Euclidean vacuum chains of independently time-smeared magnetic
letters have vanishing limiting matrix elements against the orthogonal
complement of the strong magnetic realization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Margin QFTInfra.WightmanAxiom
open Probe (Letter Slice Traces average level_pos chain realConjugate)
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {M : MomentFamily 2} {hm : RepresentsMoments Q M} (T : Traces hm) {q : ℝ}
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ s > (0:ℝ), line Q s ≤ line Q 1 * s ^ (-q))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : JointField 2 E (Fin 2)}

local notation "C" => clock r hν hS ha hl hn hu hv ht he
local notation "H" => Probe.physical_clock r hν hS ha hl hn hu hv ht he

include hp hQ hq h₂ hy hd

theorem euclidean_chain_inner_zero (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Slice, Tendsto (fun n => T.productWindow H n w (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Slice.entry)))))
    (u : space Q) (hU : ∀ x, ⟪u,I x⟫_ℂ = 0)
    {k : ℕ} (w : Fin k → Slice) (d : Fin k → ℝ) (hpos : ∀ i, 0 < d i) :
    Tendsto (fun n => ⟪u, chain C (vacuum Q) k (fun i => Complex.I * (d i : ℂ))
      (fun i => T.pulseWindow H (w i) (level_pos n))⟫_ℂ) atTop (𝓝 0) := by
  let B (n : ℕ) (i : Fin k) := T.pulseWindow H (w i) (level_pos n)
  obtain ⟨R,hR⟩ := T.translated_norm_bound r hν hS ha hl hn hu hv ht he hp hQ hq h₂ hy hd
    (fun i => (w i).b) (fun i => (w i).temporal) (fun i => (w i).smooth) (fun i => (w i).compact)
  refine ray_chain_inner_zero H B d hpos (R := R) ?_ u ?_
  · simpa only [B, realConjugate, Traces.pulseWindow] using hR
  · intro s
    obtain ⟨x,hx⟩ := ray_slice_limit T H I hI w d s
    have hh := ((innerSL ℂ u).continuous.tendsto (I x)).comp hx
    simpa only [Function.comp_def, innerSL_apply_apply, hU] using hh

theorem euclidean_chain_inner_zero_of_letters [CompleteSpace E]
    {W : JointDistribution 2 (Fin 2)} (hM : Reconstructs Q M W) (T₀ : Traces hM.1)
    (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i)
    (hw : A.Represents W) (hW : IsWightmanMultiplet W) (I : E →ₗᵢ[ℂ] space Q)
    (hI : ∀ w : List Letter, Tendsto (fun n => T₀.product H n w (vacuum Q)) atTop
      (𝓝 (I (A.vector (w.map Letter.entry)))))
    (u : space Q) (hU : ∀ x, ⟪u,I x⟫_ℂ = 0)
    {k : ℕ} (w : Fin k → Slice) (d : Fin k → ℝ) (hpos : ∀ i, 0 < d i) :
    Tendsto (fun n => ⟪u, chain C (vacuum Q) k (fun i => Complex.I * (d i : ℂ))
      (fun i => T₀.pulseWindow H (w i) (level_pos n))⟫_ℂ) atTop (𝓝 0) := by
  have hwin (v : List Slice) : Tendsto (fun n => T₀.productWindow H n v (vacuum Q)) atTop
      (𝓝 (I (A.vector (v.map Slice.entry)))) :=
    T₀.strong_window_limit r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd hr had hw hW I hI v
  exact euclidean_chain_inner_zero r hν hS ha hl hn hu hv ht he T₀ hp hQ hq h₂ hy hd I hwin
    u hU w d hpos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
