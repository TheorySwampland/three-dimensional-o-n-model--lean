module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.End.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Visit

/-! Keep the measured row equal to the central coefficient of one physical series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge

open Filter Reference MeasureTheory NonGaussian Critical
open Recovery.Letter (Word)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Joining.Passage (Sampling ComparisonData)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

structure Calibration (hν : IsFreeBoundaryState betaChi ν) (ε δ : ℝ) (M : ℕ)
    (st : Stationary V) (g : Filter ℕ) (w : ℕ → ℝ)
    (Z : ℕ → Letters A) (hκ : 0 < κ) (r : Route A (Word A m)) (f : ℕ → Layers A) where
  L : ℕ
  W : Physical.System ν V g Z st.coordinates.detector ε L
  R : ℕ → ℕ
  S : ℕ → ℕ
  a : ℕ → ℕ
  hz : ∀ i, Lower (Z i) κ
  hh : ∀ i, Homogeneous (Z i)
  geometry : Geometry.Chosen ν V.interior ε κ (max M (max L (level hν))) g w Z W.N R S a
  traced : TracedAdmits ν ε δ
  omitted : (0:Site) ∉ V.K.cell
  positive : 0 < m
  axis : Sampling V.K V.q g w κ Z
  data : ∀ μ : Schedule,
    ComparisonData ν V.interior V.U.letter r V.q g Z st.coordinates.detector ε δ hκ μ w f
  u : ∀ n, Word.Arm.Sampling (Modes V) (n+1)
  b : Jet.Solvers (fun s => chain Z (a s)) S (Modes V)
  ρ : ℝ
  Y : Jet.Fields (Modes V) (fun s => chain Z (a s))
  F : Jet.Laws A (Modes V) S
  series : Jet.Series g R V.U.letter V.interior hκ
    (q := fun s => chain Z (a s)) (fun s i => hz (a s+(i+1)))
    (fun s i => hh (a s+(i+1))) st.coordinates.detector W.sites geometry.floor u b ρ Y F
  aligned : Ray.Aligned g (layers Z) st.setup.orthonormalBasis.toBasis st.coordinates.detector
    (fun t => MvPowerSeries.subst st.coordinates.inverse
      (Letter.Center.Test.words V.estimates st.setup.dynamics.Q t)) (Jet.row R F)
  compares : ∀ μ : Schedule,
    Compares V st.coordinates.detector g w Z hκ μ r f (Jet.row R F)

theorem RowsAt.calibration {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ}
    {st : Stationary V} {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Word A m)} {f : ℕ → Layers A}
    (h : RowsAt hν ε δ M st g w Z hκ r f) :
    Nonempty (Calibration hν ε δ M st g w Z hκ r f) := by
  obtain ⟨S,χ,ha,hc,_,L,W,R,a,hz,hh,hg,ht,ho,hm,hs,hd,u,b,ρ,Y,F,hF,rfl⟩ := h
  exact ⟨L,W,R,S,a,hz,hh,hg,ht,ho,hm,hs,hd,u,b,ρ,Y,F,hF,ha,hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge
end
