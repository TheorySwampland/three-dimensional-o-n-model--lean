module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Charge

/-! Preserve the finite-window solution used to generate the
common rows, with the bounds for repricing the input moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge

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
open scoped Classical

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
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen fixedEigen_finite)
open NonGaussian MvPowerSeries

variable {V : Model Q Δ m A} {f : ℕ → Layers A} {c : ℝ}
    {T : LatticeFamily} {p : RealTest}
    {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}



def level {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) : ℕ :=
  (Reverse.charge hν).choose_spec.2.choose

structure StrongAdmits (ν : ProbabilityMeasure Ω) (ε δ : ℝ) : Prop where
  admits : Admits ν ε δ
  temporal : ∀ hν : IsFreeBoundaryState betaChi ν, ε ≤ (Reverse.charge hν).choose
  spatial : ∀ hν : IsFreeBoundaryState betaChi ν, ε ≤ (Reverse.space hν).choose

theorem strong_threshold (hν : IsFreeBoundaryState betaChi ν) :
    ∃ c > (0:ℝ), ∀ {ε δ : ℝ}, ε ≤ c → δ ≤ c → StrongAdmits ν ε δ := by
  obtain ⟨c,hc,h⟩ := threshold hν
  refine ⟨min c (min (Reverse.charge hν).choose (Reverse.space hν).choose),
    lt_min hc (lt_min (Reverse.charge hν).choose_spec.1 (Reverse.space hν).choose_spec.1),
    fun hε hδ => ?_⟩
  simp only [le_min_iff] at hε hδ
  exact ⟨h hε.1 hδ.1,fun _ => hε.2.1,fun _ => hε.2.2⟩

def SeriesData (V : Model Q Δ m A) (g : Filter ℕ) (w : ℕ → ℝ) (Z : ℕ → Letters A)
    (D : Detector A X) (hκ : 0 < κ) (S : ℕ → ℕ)
    (χ : ∀ s, ℕ → X → Reverse.Row A (S s)) : Prop :=
  ∃ (ν : ProbabilityMeasure Ω) (hν : IsFreeBoundaryState betaChi ν)
    (ε δ η : ℝ) (N : ℕ) (R a : ℕ → ℕ) (hN : D.sites ⊆ box N)
    (hq : ∀ s i, Lower (chain Z (a s) i) κ) (hh : ∀ i, Homogeneous (Z i))
    (h : Geometry.Chosen ν V.interior ε κ (level hν) g w Z N R S a),
    StrongAdmits ν ε δ ∧ (0:Site) ∉ V.K.cell ∧ 0 < m ∧ Update.Ring.Physical ν η ∧
    (∀ᶠ s in g, ∀ i < 2*R s, Update.Ring.Step ν V.interior
      (chain Z (a s) i) (chain Z (a s) (i+1)) η) ∧
    ∃ u W ρ Y H, Jet.Series g R V.U.letter V.interior hκ hq
      (fun s i => hh (a s+(i+1))) D hN h.floor u W ρ Y H ∧ χ = Jet.row R H

def StrongRows (st : Stationary V) (g : Filter ℕ) (w : ℕ → ℝ)
    (Z : ℕ → Letters A) (hκ : 0 < κ) (r : Route A (Word A m))
    (f : ℕ → Layers A) : Prop :=
  ∃ (S : ℕ → ℕ) (χ : ∀ s, ℕ → ↥(fixedEigen V.system V.orthogonal 3) → Reverse.Row A (S s)),
    Ray.Aligned g (layers Z) st.setup.orthonormalBasis.toBasis st.coordinates.detector
      (fun t => subst st.coordinates.inverse (Letter.Center.Test.words V.estimates st.setup.dynamics.Q t))
      χ ∧ (∀ μ : Schedule, Compares V st.coordinates.detector g w Z hκ μ r f χ) ∧
    SeriesData V g w Z st.coordinates.detector hκ S χ



variable {st : Stationary V}

theorem StrongRows.joint (h : StrongRows st g w Z hκ r f) :
    JointRows st g w Z hκ r f := by
  obtain ⟨S,χ,hχ,hc,_⟩ := h
  exact ⟨S,χ,hχ,hc⟩

theorem StrongRows.fixed (h : StrongRows st g w Z hκ r f) :
  ∃ (S : ℕ → ℕ) (χ : ∀ s, ℕ → ↥(fixedEigen V.system V.orthogonal 3) → Reverse.Row A (S s)),
    Ray.Aligned g (layers Z) st.setup.orthonormalBasis.toBasis st.coordinates.detector
      (fun t => subst st.coordinates.inverse (Letter.Center.Test.words V.estimates st.setup.dynamics.Q t))
      χ ∧ (∀ μ : Schedule, Compares V st.coordinates.detector g w Z hκ μ r f χ) ∧
    SeriesData V g w Z st.coordinates.detector hκ S χ := h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge
end
