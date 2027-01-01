module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label.Rows

/-! At a genuine restart the letters are exactly translates in
time. Read both comparisons on the same measured scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label

open Filter Finset Reference MeasureTheory Asymptotics
open Meet (PositiveScale window depth)
open Meet.Trajectory (Position)
open Meet.Reading (positive)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (layers gap)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Along ValidStep)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Update (Layers)
open Critical
open Selection.Letter.Packet.Field (Model)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m n L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {r : Route A (Word A m)}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l g : Filter ℕ} {w J : ℕ → ℝ}
    {S R a : ℕ → ℕ} {P : ℕ → ℤ → Letters A} {Z : ℕ → Letters A}
    {F G : ℕ → ℤ → Layers A} {D : Detector A X} {v : Letters A}
    {Q : FieldLaw 2} {Δ : ℝ}


open Chain.Scale.Report.Gain.Joining.Passage (Sampling ComparisonData MeasuredPair StationaryPair)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (spreadLayers Exchange valid_along)
open Chain.Scale.Cap.Physical (Stationary)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open NonGaussian MvPowerSeries

variable {V : Model Q Δ m A} {f : ℕ → Layers A} {c : ℝ}
    {T : LatticeFamily} {p : RealTest}
    {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}


open Layer (displacement restartDisplacement)
open Chain.Scale.Report (Track)

variable {u : ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    {h : X → H} {sensor : X → Reader A} {src : X → Source} {tab : X → Table A}

omit [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem restart_eq (D : Detector A X) (Z : ℕ → Letters A) (s : ℕ) :
    D.read (layers Z (s+1) 0) - D.read (layers Z s 1) = 0 := by
  rw [layers,layers,show move 0 (s+1) = move 1 s by unfold move; omega,sub_self]

theorem restart [l.NeBot] (Φ : Family V.K D h sensor src tab)
    (hΦ : Φ.letter 0 = V.q)
    (hdata : Bridge.Compares V D g w Z hκ μ r f χ)
    (hl : l ≤ g) (hn : 2 ≤ n)
    (hu : ∀ i, 0 < u i)
    (hw : w = Radial.Measured.cost (displacement D (layers Z)) u 1)
    (hx : ∀ x : ℕ → X, Tendsto x l (𝓝 0) →
      (∀ᶠ i in l, h (x i) = 0) →
      Track l w V.K V.q (fun i _ => Φ.letter (x i)) κ →
      Linked l w n V.K V.q κ D (fun i _ => Φ.letter (x i)) (layers Z) ∧
        StationaryPair V.U.letter V.K hκ μ r l w n D (Φ.letter ∘ x) Z f) :
    (∃ q : Linked l w n V.K (Φ.letter 0) κ D (fun s => layers Z (s+1)) (layers Z),
      Ray.Fits q χ) ∧
    (∀ x : ℕ → X, Tendsto x l (𝓝 0) →
      (∀ s, ‖x s‖ ≤ Φ.radius ∧ h (x s) = 0) →
      let y := fun s (_ : ℤ) => Φ.letter (x s)
      Track l w V.K (Φ.letter 0) y κ →
      ∃ q : Linked l w n V.K (Φ.letter 0) κ D y (layers Z), Ray.Fits q χ) ∧
    displacement D (layers Z) =O[l] w ∧
    ∀ N : ℕ, (fun i => D.read (layers Z (i+1) 0) - D.read (layers Z i 1)) =O[l] fun i => w i^N := by
  rw [hΦ]
  obtain ⟨⟨q,hq,_⟩,hs⟩ := hdata hl (show 0 < n by omega)
  refine ⟨⟨q,hq⟩,?_,by rw [hw]; exact Radial.Measured.displacement hu _ _,?_⟩
  · intro x ht hz _ hx'
    obtain ⟨p,hp⟩ := hx x ht (.of_forall fun i => (hz i).2) hx'
    exact ⟨p,hs (z := Φ.letter ∘ x) p hp⟩
  intro N
  refine Asymptotics.IsBigO.of_norm_le fun s => ?_
  rw [restart_eq,norm_zero]
  rw [hw]
  exact pow_nonneg (Radial.Measured.positive hu _ 1 s).le _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label
end
