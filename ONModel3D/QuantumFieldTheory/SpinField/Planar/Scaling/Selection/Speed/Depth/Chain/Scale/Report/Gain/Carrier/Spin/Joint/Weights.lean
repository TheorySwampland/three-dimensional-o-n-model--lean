module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Fixed

/-! The finite restart estimates suffice for convergence of the
conditional word weights, for any chosen terminal lookup. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint

open Critical Reference MeasureTheory Filter Stress NonGaussian
open Selection.Letter.Packet.Field (probability rebase Model)
open Selection.Letter.Packet.Field.Push (probability_abs measurable_probability)
open Meet.Restart (joint)
open Recovery.Plane (Realization)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Strong.Mesh (field)
open Recovery.Separation.Transfer (Square)
open Equator.Rigid (normalizedLaw axialUnit)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "M" => Meet.Restart.mesh

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {S : LatticeFamily} {p : RealTest}
    {Δ : ℝ} {c : Spacing} {L m N n : ℕ} {j : ℕ → ℕ}
    {A : Type} [Fintype A] {K : Channel (width m) A} {U W : Reader A}
    {hν : IsFreeBoundaryState betaChi ν}
    {P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)}

/-- The restarted and live word probabilities are compared on the same spins. -/
def Restarts (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (p : RealTest) (Q : FieldLaw 2)
    (Δ : ℝ) (L : ℕ) (K : Channel (width m) A) (U : Reader A)
    (P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)) : Prop :=
  ∀ (N : ℕ) (y : Word A N), ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
    ∀ k, ∀ᶠ n in axis ν S p Q m L,
      (∫ σ, |(P n).weight y σ - fixedWeight ν S Δ L K U (box N) y k n σ| ∂ν.toMeasure) ≤ r k

/-- A reader accompanying the actual field on every terminal coupling. -/
def Accompanies (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (m L : ℕ) (W : Reader A)
    (P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)) : Prop :=
  ∀ {j : ℕ → ℕ}, Tendsto j atTop (axis ν S p Q m L) → ∀ (N : ℕ) (y : Word A N),
    ∀ {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
      {π : ℕ → Ξ → Ω} {G : Ξ → Field 2},
    Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => field S (axialUnit hν) (M (Chain.radius m L (j i)))) →
    Square ρ (fun i => (P (j i)).weight y ∘ π i) (probability W (box N) y ∘ G)

theorem Restarts.accompanies (hr : Restarts ν S p Q Δ L K U P) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (s : Selection.Letter.Packet.Field.Radial.System Q Δ)
    (hc : (joint hν S p Q c).NeBot) (hm : 0 < m) (hU : FiniteReader U)
    (hx : Selection.Letter.Packet.Sensor.Approaches (Q.map fun ω => c.val • ω)
      (fun k => (Selection.Letter.Packet.Sensor.step Δ K)^[k] U) W) :
    Accompanies hν S p Q m L (rebase Q c W) P := by
  intro j hj N y Ξ _ ρ _ π G hG
  have hZ := approach_square s hG.field hx (box N) y
  have hY := fixed_square hν hS hp hQ s hc hm hj K hU (box N) y hG
  obtain ⟨r,hr,he⟩ := hr N y
  refine square_of_restarts (fun i => ((P (j i)).weight_test y).1.comp (hG.mesh i).measurable)
    (fun i _ => ((P (j i)).weight_test y).2 _) (fun _ _ _ => probability_abs _ _ _ _)
    hY hZ hr fun k => ?_
  filter_upwards [hj.eventually (he k)] with i hi
  have hY' : Measurable (fixedWeight ν S Δ L K U (box N) y k (j i)) :=
    (measurable_probability _ _ _).comp ((continuous_const_smul _).measurable.comp
      ((continuous_const_smul _).measurable.comp (hS _).1))
  have hh := integral_map (hG.mesh i).measurable.aemeasurable
    ((((P (j i)).weight_test y).1.sub hY').abs.aestronglyMeasurable (μ := ρ.map (π i)))
  rw [(hG.mesh i).map_eq] at hh
  exact hh.symm.le.trans hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint
end
