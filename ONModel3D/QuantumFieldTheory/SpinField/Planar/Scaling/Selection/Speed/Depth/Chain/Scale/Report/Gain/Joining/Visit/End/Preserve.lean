module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Trace

/-! The state, both tolerances and the prescribed localization radius stay fixed inside the traced series data. -/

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





def PreservedData (hν : IsFreeBoundaryState betaChi ν) (ε δ : ℝ) (M : ℕ)
    (V : Model Q Δ m A) (g : Filter ℕ) (w : ℕ → ℝ) (Z : ℕ → Letters A)
    (D : Detector A X) (hκ : 0 < κ) (r : Route A (Word A m)) (f : ℕ → Layers A)
    (S : ℕ → ℕ) (χ : ∀ s, ℕ → X → Reverse.Row A (S s)) : Prop :=
  ∃ (L : ℕ) (W : Physical.System ν V g Z D ε L)
    (R a : ℕ → ℕ) (hz : ∀ i, Lower (Z i) κ) (hh : ∀ i, Homogeneous (Z i))
    (h : Geometry.Chosen ν V.interior ε κ (max M (max L (level hν))) g w Z W.N R S a),
    TracedAdmits ν ε δ ∧ (0:Site) ∉ V.K.cell ∧ 0 < m ∧ Sampling V.K V.q g w κ Z ∧
    (∀ μ : Schedule, ComparisonData ν V.interior V.U.letter r V.q g Z D ε δ hκ μ w f) ∧
    ∃ u b ρ Y H, Jet.Series g R V.U.letter V.interior hκ
      (q := fun s => chain Z (a s)) (fun s i => hz (a s+(i+1)))
      (fun s i => hh (a s+(i+1))) D W.sites h.floor u b ρ Y H ∧ χ = Jet.row R H

def RowsAt (hν : IsFreeBoundaryState betaChi ν) (ε δ : ℝ) (M : ℕ)
    (st : Stationary V) (g : Filter ℕ) (w : ℕ → ℝ)
    (Z : ℕ → Letters A) (hκ : 0 < κ) (r : Route A (Word A m))
    (f : ℕ → Layers A) : Prop :=
  ∃ (S : ℕ → ℕ) (χ : ∀ s, ℕ → ↥(fixedEigen V.system V.orthogonal 3) → Reverse.Row A (S s)),
    Ray.Aligned g (layers Z) st.setup.orthonormalBasis.toBasis st.coordinates.detector
      (fun t => subst st.coordinates.inverse (Letter.Center.Test.words V.estimates st.setup.dynamics.Q t))
      χ ∧ (∀ μ : Schedule, Compares V st.coordinates.detector g w Z hκ μ r f χ) ∧
    SeriesData V g w Z st.coordinates.detector hκ S χ ∧
    PreservedData hν ε δ M V g w Z st.coordinates.detector hκ r f S χ


theorem PreservedData.traced {M : ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (h : PreservedData hν ε δ M V g w Z D hκ r f S χ) :
    TracedData V g w Z D hκ r f S χ := by
  obtain ⟨L,W,R,a,hz,hh,hg,had,ho,hm,hs,hc,u,b,ρ,Y,H,hser,he⟩ := h
  exact ⟨ν,hν,ε,δ,L,W,R,a,hz,hh,lower hg (le_max_right ..),had,ho,hm,hs,hc,u,b,ρ,Y,H,hser,he⟩

theorem RowsAt.traced {M : ℕ} {st : Stationary V} (hν : IsFreeBoundaryState betaChi ν)
    (h : RowsAt hν ε δ M st g w Z hκ r f) : TracedRows st g w Z hκ r f := by
  obtain ⟨S,χ,ha,hc,hs,htr⟩ := h
  exact ⟨S,χ,ha,hc,hs,htr.traced hν⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge
end
