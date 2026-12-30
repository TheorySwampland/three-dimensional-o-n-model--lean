module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Scaled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Result
import Mathlib.Tactic.NormNum

/-! The critical quiet centres form a nonempty compact family of primary laws.
One choice of the angular table supplies both the calm sequences at these
laws and curvature charts with arbitrarily small exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter MeasureTheory Set
open Selection.Speed (spacing)
open Equator.Quiet (centres width)
open Loop.Time (Ready)
open scoped Topology

/-- The centres of the original critical probe on windows of width 2048. -/
def quietLaws (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest)
    (a b z : ℝ) (gate : ℕ → ℝ) : Set (FieldLaw 2) :=
  centres (law ν S (probeUnit ν S p) ∘ spacing)
    (Window.table (Loop.Time.potential (Plane.entropy ν) a b) z) gate (width 2048)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a b z C γ : ℝ} {gate : ℕ → ℝ}

theorem quiet_family (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hr : Ready (Plane.entropy ν) a b z gate C γ) :
    (quietLaws ν S p a b z gate).Nonempty ∧ IsCompact (quietLaws ν S p a b z gate) ∧
      quietLaws ν S p a b z gate ⊆ primaryLaws ν S p := by
  have hD : 0 ≤ (2048 : ℝ) := by norm_num
  obtain ⟨ht,hs⟩ := Equator.Quiet.tables hr.angle hr.rate.1 hD (by norm_num)
  exact ⟨Equator.Quiet.centres_nonempty (probe_trajectory hν hS hp) hr.bounded ht hs,
    Equator.Quiet.centres_compact hν hS hp hr.bounded ht (Equator.Quiet.room hD),
    Axis.MagneticNet.critical_primary hν hS hp hr⟩

theorem quiet_sequence (hr : Ready (Plane.entropy ν) a b z gate C γ)
    {P : FieldLaw 2} (hP : P ∈ quietLaws ν S p a b z gate) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto ((law ν S (probeUnit ν S p) ∘ spacing) ∘ t) atTop (𝓝 P) ∧
      Loop.Time.Recovery.Calm (Plane.entropy ν) a b z γ t := by
  obtain ⟨k,t,q,hk,ht,hl,hf,hY⟩ := hP
  exact ⟨t,ht,hY,hr.calm hk ht hl hf⟩

theorem quiet_charts (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    ∃ (a b z : ℝ) (gate : ℕ → ℝ) (C γ : ℝ), Ready (Plane.entropy ν) a b z gate C γ ∧
      let F := quietLaws ν S p a b z gate
      F.Nonempty ∧ IsCompact F ∧ F ⊆ primaryLaws ν S p ∧
      ∀ ξ > (0:ℝ), ∃ O : Set (FieldLaw 2), (∀ P ∈ F, O ∈ 𝓝 P) ∧
        ∃ A : Peak.Curvature.Chart (law ν S (probeUnit ν S p) ∘ spacing)
            F O (fun P => -Equator.Quiet.Level.part hν hS hp P), A.β < ξ := by
  obtain ⟨a,b,z,gate,C,γ,hr⟩ := Axis.MagneticNet.critical_ready hν hS hp
  obtain ⟨hn,hc,hF⟩ := quiet_family hν hS hp hr
  exact ⟨a,b,z,gate,C,γ,hr,hn,hc,hF,fun _ hξ =>
    Equator.Quiet.Profile.chart hν hS hp hF hc hξ⟩
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
