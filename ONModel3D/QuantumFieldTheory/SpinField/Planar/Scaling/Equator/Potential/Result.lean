module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Observation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Intrinsic angular potential from individual physical columns, with
finite total increment and uniform time-label control prior to selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

open Critical NonGaussian
open Selection.Speed (spacing)

/-- Boundedness of the potential gives the whole-line integral with
a single bound for all field laws, including nonstationary ones. -/
theorem integrable_total {X : Type*} {S : ℝ → X → X} {m δ : X → ℝ}
    {K : Set X} {C : ℝ} {P : X}
    (hi : Increment K S m δ) (hb : ∀ Q ∈ K, |m Q| ≤ C) (hP : P ∈ K) :
    Integrable (fun t => δ (S t P)) ∧ Real.pi * (∫ t, δ (S t P)) ≤ C + C := by
  have hpos (t : ℝ) : 0 ≤ δ (S t P) := hi.nonneg _ (hi.invariant P hP t)
  have hbound (a b : ℝ) : Real.pi * (∫ t in a..b, δ (S t P)) ≤ C + C :=
    (le_abs_self _).trans (total hi hb hP a b)
  have hneg : Tendsto (fun r : ℝ => -r) atTop atBot := tendsto_neg_atTop_atBot
  have hf : Integrable (fun t => δ (S t P)) := by
    refine integrable_of_intervalIntegral_norm_bounded ((C + C) / Real.pi)
      (fun r => (hi.integrable P hP (-r) r).1) hneg tendsto_id (.of_forall fun r => ?_)
    simp only [Real.norm_of_nonneg (hpos _)]
    exact (le_div_iff₀' Real.pi_pos).mpr (hbound _ _)
  exact ⟨hf, le_of_tendsto' ((intervalIntegral_tendsto_integral hf hneg tendsto_id).const_mul
    Real.pi) fun _ => hbound _ _⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {δ : FieldLaw 2 → ℝ} {M U : ℝ → ℝ → ℝ → ℝ} {B : ℝ}
  {b : ℕ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- The same potential, continuous along its own orbit and upper
semicontinuous in the law, controls all three real-angle experiments. -/
theorem Observation.joint (H : Observation ν S p δ M U b B)
    (T : Secant ν S p δ) (hT : T.Budget)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) (hi : Inner M ρ B) :
    ∃ (m : FieldLaw 2 → ℝ) (C : ℝ), Increment (clusterLaws ν S p) (Orbit.timeAct p) m δ ∧
      UpperSemicontinuousOn m (clusterLaws ν S p) ∧
      (∀ P ∈ clusterLaws ν S p, |m P| ≤ C) ∧
      (∀ P ∈ clusterLaws ν S p, Integrable (fun t => δ (Orbit.timeAct p t P)) ∧
        Real.pi * (∫ t, δ (Orbit.timeAct p t P)) ≤ C + C) ∧
      AtZero (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p) (Orbit.timeAct p) m M ∧
      AtZero (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p) (Orbit.timeAct p) m U ∧
      AtZero (law ν S (probeUnit ν S p) ∘ spacing) (clusterLaws ν S p) (Orbit.timeAct p) m
        (mixture M ρ) := by
  obtain ⟨m, C, hinc, hv, hu, hb, _⟩ := probe_bounded hν hS hp
    ((H.source T hT hν hS hp).input hν hS hp)
  exact ⟨m, C, hinc, hu, hb, fun _ hP => integrable_total hinc hb hP,
    H.sector.joint hi H.aperture.small hv⟩

/-- A source for the global argument at the actual moving apertures
from pulse words, single-radius variation and the loop contacts. -/
theorem ArmLimit.source {f : ℕ → FieldLaw 2 → ℝ}
    {F : ℝ × ℝ → ℝ} {G L : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {z c C D K H E : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x y : Ω → ℝ} {R : ℝ}
    (h : ArmLimit ν S p L X f) (q : Observation ν S p (deficit f) M U b B)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hl : Window.Pulse.Lattice L X D K H E) (hK : 0 ≤ K) (hH : 0 < H) (hE : 0 < E)
    (hx : Measurable x) (hxy : ∀ᵐ r ∂μ, |x r| ≤ R ∧ |y r| ≤ R)
    (ha : Window.Pulse.Average L X G μ x y) (hs : Window.Secant F G z c C)
    (hc : 0 < c) (hloc : Local (Window.table F z)) (hi : Inner M ρ B) (hz : Real.exp z ≤ B) :
    Nonempty (Source ν S p (deficit f) (mixture M ρ ∘ opening z)) := by
  obtain ⟨T, _, _, hT⟩ := h.budget hν hS hp hl hK hH hE hx hxy ha hs hc hloc
  exact ⟨q.power T hT hν hS hp hi hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
