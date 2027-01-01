module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Chart

/-! Fix a spherical trial before taking its spin approximation.
Only the size of the removed region enters the uniform cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open MeasureTheory StatisticalMechanics NonGaussian Filter Carrier Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine)
open Joining.Experiment (Family)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m : ℕ} {κ : ℝ} {f : Family (ℕ × ℕ) A ν m}

open Model
open Real (exp)

variable [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} (y : Model f κ) (t : Balance.Track A ρ J b G)
    {j : ℕ} {v : Site} {R : ℕ}

open Stress.Fixed.Construction.Mesh.Root
variable {H d C D M : ℝ} {B : ℕ → ℝ} {k start j' : ℕ}

open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root.Block (region)
variable {p Z : ℝ} {r : ℕ}

open Critical QFTInfra.Foundation
open Planar.Recovery (Cut)
open Planar.Recovery.Cell (Row atom)
open Planar.Recovery.Strong.Mesh (field)
open Shield.Frontier (Bounded)
open Spherical.Pressure (Tower)
open scoped Topology
local notation "axis" => (atTop.curry atTop : Filter (ℕ × ℕ))

structure Disk (j : ℕ) (v : Site) (R : ℕ) (C : ℝ) where
  S : LatticeFamily
  z : Spacing → Spacing
  a : ℕ → Spacing
  μ : FieldLaw 2
  Δ : ℝ
  cuts : ℕ → Cut
  shell : Set (Point 2)
  inner : ℕ → Set Site
  r : ℕ
  p : ℝ
  H : ℝ
  u : ℝ
  K : ℕ
  n : ℕ
  depth : ℕ
  radius : ℝ
  budget : ℝ
  slope : ℝ
  V : ℕ → Type
  [group : ∀ i, NormedAddCommGroup (V i)]
  [space : ∀ i, NormedSpace ℝ (V i)]
  orbit : Tower V depth radius budget slope
  point : ∀ i, V i
  payoff : (Probe → ℝ) → ℝ
  raw : IsRawField S
  tend : Tendsto (fun i => Scaling.law ν S z (a i)) atTop (𝓝 μ)
  conformal : Stress.ConformalLaw μ Δ
  reflection : Planar.Recovery.Layer.Match.Sphere.Positive μ Δ
  sensors : Planar.Recovery.Block.Generates shell μ cuts
  punctured : 0 ∉ shell
  short : ∀ x ∈ shell, Critical.Interaction.radius x < 1
  complete : Planar.Recovery.Block.Distance.One inner
    (fun i => (region 0 (y.L (j,i)) (box (combine r m)) : Set Site)ᶜ) ν S z a cuts
  cover : ∀ᶠ i in atTop, (region 0 (y.L (j,i)) (box (m+R+1)) : Set Site) ⊆ inner i
  reaches : ∀ᶠ i in atTop, Extract.Plane (f.rows (j,i)) (y.P (j,i)) v r
  small : ∀ᶠ i in atTop, (3/2:ℝ)^((f.layout (j,i)).leaf.card) ≤ p
  positive : 0 < p
  upper : 0 < H
  tiny : 0 ≤ u
  capacity : 8*K*u ≤ 1
  cells : ((box r).card:ℝ) ≤ C*Energy.volume R
  initial : (n:ℝ) ≤ C*Energy.volume R
  terminal : H ≤ exp (C*Energy.volume R)
  follow : ∀ i < depth, point (i+1) = orbit.T i (point i)
  interior : ∀ i ≤ depth, ‖point i‖ ≤ radius+radius
  partition : 0 < orbit.Z 0 (point 0)
  denominator : ∀ᶠ i in atTop, orbit.Z 0 (point 0)/2 ≤ normalizer f t (j,i)
  measurable : Measurable payoff
  bounded : ∀ x, payoff x ∈ Set.Icc (0:ℝ) p
  paired : Retained (scalar orbit point) K depth u H 0 n 1 (common payoff μ Δ : ℂ)
  entries : ∀ l (q : Row l), Tendsto (fun i =>
    ∫ σ in atom cuts l (field S z (a i)) q, outer y (j,i) p v r σ ∂ν.toMeasure) atTop
      (𝓝 (∫ ω in {ω | Planar.Recovery.Cell.read cuts l ω = q},
        cutoff payoff p (Reflection.read (reflectedAt Δ) ω) ∂μ.toMeasure))

attribute [instance] Disk.group Disk.space

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
