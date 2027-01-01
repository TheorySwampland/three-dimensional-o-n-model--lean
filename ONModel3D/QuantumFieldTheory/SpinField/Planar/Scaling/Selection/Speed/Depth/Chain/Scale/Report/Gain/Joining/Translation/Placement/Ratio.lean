module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Recurrent.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Stationary

/-! The two deterministic scale factors multiplying the fields on a common visit converge to the same strictly positive limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Equator.Rigid (axialUnit normalizedLaw)
open NonGaussian
open Recovery.Strong.Mesh (field)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {c : Spacing} {m L : ℕ}
    {D : Field 2 → Field 2} {V : Set (Point 2)}

open Experiment.Reading (shrink reciprocalWidth)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Field (adjusted factor_limit)
open Carrier.Spin.Joint (readerScale readerScale_limit readerScale_eq)
open Recovery.Plane (Realization)
variable {Δ : ℝ} {k : ℕ} {j : ℕ → ℕ}

open Recovery.Layer.Band.Tree (combine)
open Uniqueness.Rank.Radial.Wall.Read (gain)

def unitAt (hν : IsFreeBoundaryState betaChi ν) (m L i : ℕ) :=
  readerScale hν (Chain.radius m L i)

def adjustedAt (hν : IsFreeBoundaryState betaChi ν) (Δ : ℝ) (m L k i : ℕ) :=
  Selection.Letter.Packet.Field.factor ν Δ m k (Chain.radius m L (i-k)) * unitAt hν m L i

theorem adjusted_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (Δ : ℝ) (m L : ℕ) {i : ℕ} (hi : k ≤ i) (σ : SpinConfiguration 2) (f : SpinTest 2) :
    adjustedAt hν Δ m L k i * sample hν S m L i σ f =
      unitAt hν m L (i-k) * ((shrink Δ m)^[k] (sample hν S m L (i-k) σ)) f := by
  have he (a b : ℕ) : (combine m)^[b] (Chain.radius m L a) = Chain.radius m L (a+b) := by
    induction b with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,Nat.add_succ,Chain.radius]
  have hh := congrArg (fun ω : Field 2 => ω f)
    (shrink_field hν hS Δ m (Chain.radius m L (i-k)) k σ)
  rw [adjusted,he,Nat.sub_add_cancel hi,readerScale_eq hν,readerScale_eq hν] at hh
  obtain ⟨g,hg⟩ := shrink_pulls Δ m k f
  rw [hg] at hh ⊢
  rw [adjustedAt,mul_assoc]
  exact hh.symm

theorem unit_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) (hΔ : Stress.ConformalLaw Q Δ)
    (hj : Tendsto j atTop (Chain.axis ν S p Q m L)) (k : ℕ) :
    Tendsto (fun i => unitAt hν m L (j i-k)) atTop (𝓝 (c.val / Uniqueness.Rank.Radial.Wall.Read.gain Q)) ∧
    Tendsto (fun i => adjustedAt hν Δ m L k (j i)) atTop (𝓝 (c.val / Uniqueness.Rank.Radial.Wall.Read.gain Q)) := by
  have ht := Chain.on_axis hν hS hp hQ hc hm L
  have hu := ht.comp ((fixed_back hν hS hp hQ (Meet.Restart.scales hΔ)
    (log_width hm) (Real.log (width L)) k).comp hj)
  have hf := (factor_limit hν hS hp hQ hΔ hc m k).comp hu
  have hh := readerScale_limit hν hS hp hQ hc ((ht.comp hj).mono_right inf_le_left)
  refine ⟨readerScale_limit hν hS hp hQ hc (hu.mono_right inf_le_left),?_⟩
  simpa only [one_mul] using! hf.mul hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
