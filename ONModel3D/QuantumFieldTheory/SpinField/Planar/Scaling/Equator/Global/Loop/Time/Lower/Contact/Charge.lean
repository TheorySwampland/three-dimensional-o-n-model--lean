module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Transfer
public import UniqueCFT.Entropy.Contact.Exhaust
public import UniqueCFT.Entropy.Contact.Cut
import Mathlib.Tactic.Positivity

/-! From the exact measured readout to conditional information on open arm probes. -/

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

open PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

/-- The lattice realization can enlarge the right test before
comparing the smaller partner. The left test and disk stay fixed. -/
def Detected (Ω : H) (M : Set ℂ → VonNeumannAlgebra H)
    (t x : ℕ → ℝ) (U : Ultrafilter ℕ) (s u v : ℝ) : Prop :=
  ∀ ω : ℕ → Circle × ℂ, (∀ i, (ω i).2 ∈ cell) →
    ∀ {L R : Set ℂ}, ArmProbe (exp s) (u*exp s) (v*exp s) L R →
    IsOpen L → IsOpen R →
    ∃ T : Set ℂ, IsOpen T ∧ R ⊆ T ∧ ArmProbe (exp s) (u*exp s) (v*exp s) L T ∧
      Light.Trials U Ω (M T) (M (ball 0 (exp s))) (join (M (ball 0 (exp s))) (M L))
        (test t ω T) (center t x ω) (joint t x ω L)

theorem interior_bound (hν : IsFreeBoundaryState betaChi ν) (hU : (U : Filter ℕ) ≤ atTop)
    (hx : Tendsto x U (𝓝 s)) (he : ArmLimit (entropy ν) t U x e)
    (hu : 0 < u) (hv : 0 < v) (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M)
    (hd : Detected Ω M t x U s u v)
    {L R : Set ℂ} (hp : ArmProbe (exp s) (u*exp s) (v*exp s) L R)
    (hl : IsOpen L) (hr : IsOpen R) :
    chargeAt Ω (M (ball 0 (exp s))) (join (M (ball 0 (exp s))) (M L)) (M R) ≤
      ENNReal.ofReal (e u + e v - e (u+v)) := by
  obtain ⟨ω,hω,hw⟩ := place hν hU hx he hu hv
  obtain ⟨T,ht,hR,ht',htrial⟩ := hd ω hω hp hl hr
  have hL := subset_closure.trans ht'.left_inside
  have hT := subset_closure.trans ht'.right_inside
  have h₀ : Disjoint (ball 0 (exp s)) L :=
    Set.disjoint_left.mpr fun _ hz hy => (hL hy).2 (ball_subset_closedBall hz)
  have h₁ : Disjoint (ball 0 (exp s)) T :=
    Set.disjoint_left.mpr fun _ hz hy => (hT hy).2 (ball_subset_closedBall hz)
  have h₂ : Disjoint L T :=
    (left_right_disjoint (exp s) (mul_pos hu (exp_pos _)).le
      (mul_pos hv (exp_pos _)).le).mono hL hT
  refine (chargeAt_mono Ω _ _ (hm.isotone hR)).trans ?_
  exact Light.transfer hΩ (hm.matrix _ isOpen_ball isBounded_ball)
    (hm.matrix _ ht ht'.right.bounded) (hm.matrix _ hl ht'.left.bounded)
    (hm.locality h₀) ((hm.locality h₁).join_left (hm.locality h₂)) htrial (hw ht')

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
