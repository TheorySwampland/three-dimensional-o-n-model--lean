module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Weights
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Letter.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Output

/-! Pass the measured magnetic jets to the full weighted table.
Choose the weights once, with the visibility cost of every order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic

open Chart Set Filter Module
open Network.Flow (Response)
open scoped Topology

variable {Ω G E : Type} [MeasurableSpace Ω] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Ω → ℝ} {hc : ∀ ω, 0 ≤ c ω} {hm : Measurable c}
    {o : ℝ → Network.Table.Map Ω} {ρ K β : ℝ}
    (R : Response G c hc hm o 0 1 ρ K)
    {P : Network.Table.Map Ω → G →L[ℝ] E} {J : G ≃L[ℝ] E}
    {N : Network.Table.Map Ω → G →L[ℝ] G}

open Speed.Depth.Chain.Scale.Nearby (TableSpace)
open Speed.Depth.Radial.Magnetic
open UniqueCFT.Rigidity.Arc (complexSeries scalar)
open scoped Speed.Depth.Chain.Scale.Nearby

variable {ι α A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
    [CompleteSpace G] (b : Basis ι ℝ E)
    {F : ι → MvPowerSeries ι ℝ} {p : Letter.Pattern A → MvPowerSeries ι ℝ}
    {O : Terminal.Observation ι α}
    {g : Letter.Pattern A → Network.Table.Map Ω → ℝ} {L : ℝ} {B : Letter.Pattern A → ℝ}


open UniqueCFT.Rigidity.Arc (QuotientRing)
open Reference

variable [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K₀ : Channel m A} {b₀ : Basis ι ℝ X} {p₀ : Letters A}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
theorem actual_table (a : StationaryCoordinates K₀ b₀ p p₀ F)
    (hβ : 0 < β) (hb : β ≤ 1) (hP : AnalyticAt ℝ P (o β))
    (hJ : P (o β) = J.toContinuousLinearMap)
    (q : ∀ M, Direction.Evaluation (insertion R b hβ hb hP hJ) a.drift M a.experiment.zero)
    (ho : Selection.Scale.OneLoss O) (hO : Discrete a.drift O)
    (hL : 0 ≤ L) (hB : ∀ t, 0 ≤ B t) (hg : ∀ t, Strip.Geometric (g t) (o β) L (B t))
    (hp : ∀ M t, (q M).value 0 (g t) =
      Separated.project a.drift M (QuotientRing.read a.drift M (MvPowerSeries.subst a.inverse (p t)))) :
    ∃ u Z, Trace.TableData a.drift (MvPowerSeries.subst a.inverse ∘ p) u Z := by
  obtain ⟨hj,ha⟩ := row_readings R b hβ hb hP hJ q (p := MvPowerSeries.subst a.inverse ∘ p)
    (fun t => (hg t).analytic) hp
  obtain ⟨u,hu,hu',hc,ht,hp',Z,hZ,he⟩ :=
    letter_extension R b (Actual.Test.tests A) Meet.Reading.cubes Actual.price hβ hb hP hJ
      hL hB hg a.experiment.zero a.experiment.flat ho hO hj ha
  exact ⟨u,Z,hu,hu',hc,ht,hp',hZ,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
end
