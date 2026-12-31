module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Mesh
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Phase

/-! Translation of the inner observation commutes with both weak limits and bounded local approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Critical NonGaussian Stress.Fixed
open Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing (jump continuous_jump)
open Recovery.Smooth.Exterior
open scoped BoundedContinuousFunction
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {b K : ℕ} {D : ℝ} {μ : FieldLaw 2}

def Decay (μ : FieldLaw 2) (b K : ℕ) (D : ℝ) : Prop :=
  ∀ r s L : ℕ, 1 ≤ r → 2*(K*(r+b*s)) ≤ L → ∀ a ∈ box s,
  ∀ F G : Field 2 → ℝ, ∀ M : ℝ,
    Measurable[information (core r)] F → Measurable[information (outside L)] G →
    (∀ ω, |F ω| ≤ 1) → (∀ ω, |G ω| ≤ M) →
    |((fwdDiff a)^[b] (pairing μ F G)) 0| ≤ D * ((↑(r+b*s):ℝ)/L)^b * M

theorem mesh_limit {Q : ℕ → FieldLaw 2}
    (hq : Tendsto Q atTop (𝓝 μ)) (h : ∀ i, OnMesh (Q i) b K D) : OnMesh μ b K D := by
  intro r s L hr hl a ha F G M hf hg hx hy
  have hp (x : Site) : Tendsto (fun i => pairing (Q i) F G x) atTop (𝓝 (pairing μ F G x)) := by
    have hc : Continuous (Meet.Restart.shift x) := ((Reference.translate x).precomp ℝ).continuous
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hq
      (F.compContinuous ⟨_,hc⟩ * G)
  exact le_of_tendsto (difference_limit hp a b 0).abs
    (.of_forall fun i => h i r s L hr hl a ha F G M hf hg hx hy)

theorem OnMesh.decay (h : OnMesh μ b K D)
    (hs : ∀ x, MeasurePreserving (Meet.Restart.shift x) μ.toMeasure μ.toMeasure) :
    Decay μ b K D := by
  intro r s L hr hl a ha F G M hf hg hx hy
  obtain ⟨A,hA,hA',hA''⟩ := approximate μ hf (.of_forall hx)
  obtain ⟨B,hB,hB',hB''⟩ := approximate μ hg (.of_forall hy)
  have hb := Controlled.uniform (u := fun i => ⇑(B i)) (hg.mono (information_le _) le_rfl)
    (.of_forall hy) (fun i => (B i).continuous.measurable) hB' hB''
  have hp (x : Site) : Tendsto (fun i => pairing μ (A i) (B i) x) atTop
      (𝓝 (pairing μ F G x)) := by
    have he : ∀ᵐ ω ∂μ.toMeasure, Tendsto (fun i => A i (Meet.Restart.shift x ω)) atTop
        (𝓝 (F (Meet.Restart.shift x ω))) := (hs x).quasiMeasurePreserving.ae hA''
    have hu := Controlled.uniform (u := fun i => ⇑(A i) ∘ Meet.Restart.shift x)
      ((hf.mono (information_le _) le_rfl).comp (hs x).measurable)
      (.of_forall fun ω => hx _) (fun i => (A i).continuous.measurable.comp (hs x).measurable)
      (fun i _ => hA' i _) he
    exact hu.product hb
  exact le_of_tendsto (difference_limit hp a b 0).abs
    (.of_forall fun i => h r s L hr hl a ha (A i) (B i) M (hA i) (hB i) (hA' i) (hB' i))

theorem decay (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) {z : Spacing → Spacing} {u : ℕ → ℕ} (hu : ∀ i, 0 < u i)
    (hl : Tendsto (fun i => law ν S z (reciprocal (u i) (hu i))) atTop (𝓝 μ))
    (hs : ∀ x, MeasurePreserving (Meet.Restart.shift x) μ.toMeasure μ.toMeasure) (b : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ D : ℝ, 0 < D ∧ Decay μ b K D := by
  obtain ⟨K,hK,D,hD,hd⟩ := mesh hν ht b
  exact ⟨K,hK,D,hD,(mesh_limit hl (fun i => hd S hS z _ (hu i))).decay hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
