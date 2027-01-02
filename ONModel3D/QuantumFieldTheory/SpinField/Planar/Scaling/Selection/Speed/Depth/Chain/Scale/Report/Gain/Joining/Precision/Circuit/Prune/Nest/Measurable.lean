module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Stability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Remove cylinder approximations after the scale has been chosen, for arbitrary bounded tests in the magnetic records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest

open Critical NonGaussian MeasureTheory Filter Finset
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Equator.Rigid (normalizedLaw)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Layer.Match.Sphere (unit)
open Thermal.Bond.Single (field reciprocalScale)
open Shield.Cascade
open scoped Classical Topology

variable {Q : FieldLaw 2} {Δ D : ℝ} {n : ℕ} {s : Radial.System Q Δ}
    {ι : Type} {a : ι → Ring} {S T : Finset ι} {i j : ι}
    {b : Ring} {f : Point 2 → Point 2} {k : Point 2 → ℝ}
    {X Y : ι → Field 2 → ℝ}
local notation "ρ" => QFTInfra.Foundation.radius (d := 2)
local notation "μ" => normalizedLaw Q
local notation "m₀" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "t₀" => dyadic n
local notation "e₀" => rarity n
local notation "q₀" => saving n D

open Recovery.Strong.Magnetic (info)
open Real (exp)

theorem Plan.admitted (p : Plan s D n) : Admitted μ t₀ D := by
  intro ι a S X hs hm hu he
  have h₀ (i : ι) : ∃ F : ℕ → Field 2 → ℝ, i ∈ S →
      (∀ k, Cylinder (a i).zone (F k)) ∧ Joint.Approx μ (X i) F := by
    by_cases hi : i ∈ S
    · obtain ⟨F,hF⟩ := Joint.approximate μ (hm i hi) (hu i hi)
      exact ⟨F,fun _ => hF⟩
    exact ⟨0,fun hi' => (hi hi').elim⟩
  choose F hF using h₀
  have hT : 0 < t₀ := zero_lt_one.trans p.wide
  have ht := Joint.Approx.product (D := S) (g := fun k i => F i k)
    (fun i hi => (hF i hi).2)
  have hfreq : ∀ᶠ k in atTop, ∀ i ∈ S, (∫ ω, F i k ω ∂m₀) ≤ e₀ := by
    rw [eventually_all_finset]
    intro i hi
    have hh : exp (-t₀) < e₀ := Real.exp_lt_exp.mpr (by linarith only [hT])
    exact (hF i hi).2.mean.eventually_le_const ((he i hi).trans_lt hh)
  rw [← neg_mul,Real.rpow_mul_natCast hT.le]
  refine le_of_tendsto ht.mean ?_
  filter_upwards [hfreq] with k hk
  exact p.estimate hs (X := fun i => F i k)
    ⟨fun i hi => by rw [Set.image_id]; exact (hF i hi).1 k,
      fun i hi => ((hF i hi).2.bounded k).2,hk⟩

variable {u : RealTest} {ν : ProbabilityMeasure (SpinConfiguration 2)} {L : LatticeFamily}

theorem admitted (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hL : IsRawField L) (hu : u ≠ 0) (hQ : Q ∈ clusterLaws ν L u) (hD : 0 < D) :
    ∀ᶠ n in atTop, Admitted μ (dyadic n) D := by
  filter_upwards [prepare s hν hL hu hQ hD] with n hn
  obtain ⟨p⟩ := hn
  exact p.admitted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Nest
end
