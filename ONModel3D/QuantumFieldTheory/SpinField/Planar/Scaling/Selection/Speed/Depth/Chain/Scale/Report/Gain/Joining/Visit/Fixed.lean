module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Strong

/-! Choose the measured expansion on the whole axis first. This
pins the row at the detector and its pullback before the ideal
generators, the ordering and the visiting subsequence are supplied. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge

open Critical Filter MeasureTheory Reference Meet.Posterior
open Recovery.Letter (Word)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Cap.Physical (Stationary)
open Selection.Letter.Packet.Field (Model)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen fixedEigen_finite)
open Update (Layers)
open MvPowerSeries
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ κ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {st : Stationary V}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {hκ : 0 < κ}
    {r : Route A (Word A m)} {f : ℕ → Layers A}

set_option maxHeartbeats 1300000 in
theorem StrongRows.calibrated [g.NeBot] (h : StrongRows st g w Z hκ r f) :
    let _ := fixedEigen_finite V.system V.orthogonal 3
    let X := ↥(fixedEigen V.system V.orthogonal 3)
    let b := st.setup.orthonormalBasis.toBasis
    let D := st.coordinates.detector
    let p := fun t => subst st.coordinates.inverse
      (Letter.Center.Test.words V.estimates st.setup.dynamics.Q t)
    ∃ (S : ℕ → ℕ) (χ : ∀ s, ℕ → X → Reverse.Row A (S s)) (a : Row (Test.tests A) X),
      Ray.Aligned g (layers Z) b D p χ ∧
      (∀ μ : Schedule, Compares V D g w Z hκ μ r f χ) ∧
      SeriesData V g w Z D hκ S χ ∧
      Row.Returns g (measured_rows χ) a ∧
      a.forward D = FormalMultilinearSeries.id ℝ X 0 ∧
      (∀ x, first (a.forward (D.pull V.K)) x = x) ∧ Chart.words b V.q a = p ∧
      ∀ {l : Filter ℕ} [l.NeBot], l ≤ g →
        ∀ a', Row.Returns l (measured_rows χ) a' ↔ a' = a := by
  intro inst X b D p
  obtain ⟨S,χ,ha,hcmp,hdata⟩ := h.fixed
  obtain ⟨a,hr,hd,ht,hp⟩ := ha.stationary st.coordinates.experiment (directions X)
  refine ⟨S,χ,a,ha,hcmp,hdata,hr,hd,ht,hp,?_⟩
  intro l _ hl a'
  exact ⟨hr.unique_of_le hl,fun he => he.symm ▸ hr.restrict hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge
end
