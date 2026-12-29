module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Select
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the straight-arm defect to finite information readings in the original boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Contact

open Filter MeasureTheory Set Real StatisticalMechanics Metric
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t x : ℕ → ℝ}
  {U : Ultrafilter ℕ} {s u v : ℝ} {e : ℝ → ℝ}

private theorem tendsto_reading (hν : IsFreeBoundaryState betaChi ν) (N r : ℝ)
    (L R : Set ℂ) (ω : Circle × ℂ) :
    Tendsto (fun n => Light.reading (Plane.record n ∅) (sites ω (magnify N R))
      (sites ω (ball 0 (N*r))) (sites ω (ball 0 (N*r) ∪ magnify N L))) atTop
      (𝓝 (probeJoint (entropy ν) N r L R ω - probeDisk (entropy ν) N r R ω)) := by
  have h := Plane.box hν
  rw [show probeJoint (entropy ν) N r L R ω - probeDisk (entropy ν) N r R ω =
      Light.reading (entropy ν) (sites ω (magnify N R))
        (sites ω (ball 0 (N*r))) (sites ω (ball 0 (N*r) ∪ magnify N L)) by
    simp only [probeJoint,probeDisk,Partition.sampleInfo,cmi,Finset.union_empty,
      Finset.empty_union,Light.reading]
    ring]
  exact ((h.read _).sub (h.read _)).sub ((h.read _).sub (h.read _))

/-- The pose is fixed before either of the compact interior tests. -/
theorem place (hν : IsFreeBoundaryState betaChi ν) (hU : (U : Filter ℕ) ≤ atTop)
    (hx : Tendsto x U (𝓝 s)) (he : ArmLimit (entropy ν) t U x e)
    (hu : 0 < u) (hv : 0 < v) :
    ∃ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) ∧
    ∀ {L R : Set ℂ}, ArmProbe (exp s) (u*exp s) (v*exp s) L R →
      ∀ δ > (0:ℝ), ∀ᶠ i in U, ∀ᶠ n in atTop,
        Light.reading (Plane.record n ∅) (sites (ω i) (magnify (exp (t i)) R))
          (sites (ω i) (ball 0 (exp (t i)*exp (x i))))
          (sites (ω i) (ball 0 (exp (t i)*exp (x i)) ∪ magnify (exp (t i)) L)) ≤
          e u + e v - e (u+v) + δ := by
  obtain ⟨ω,hω,hw⟩ := select hν hU hx he hu hv
  refine ⟨ω,hω,?_⟩
  intro L R hp δ hδ
  have hb := hp.eventually_le (Plane.strip hν).submod (by positivity) (by positivity)
    hx.rexp (T := fun i => exp (t i)) (Eventually.of_forall fun _ => exp_pos _)
  filter_upwards [hw δ hδ,hb] with i hi hi'
  exact ((tendsto_reading hν _ _ _ _ (ω i)).eventually_lt_const
    ((hi' (ω i)).trans_lt hi)).mono fun _ hn => hn.le

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
