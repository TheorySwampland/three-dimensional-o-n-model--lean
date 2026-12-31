module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Table

/-! The same measured jets test the period and extend the magnetic
table. The output labels may be one component of a larger network. -/

public section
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

open Critical NonGaussian Reference
open Letter.Packet.Field
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Separated (along speed)
open scoped Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (w : Neutral s) {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (b : Basis (Fin r) ℝ E) [CompleteSpace G]
    (hβ : 0 < β) (hb : β ≤ 1) (hP : AnalyticAt ℝ P (o β))
    (hJ : P (o β) = J.toContinuousLinearMap)
    (q : ∀ M, Direction.Evaluation (insertion R b hβ hb hP hJ) a.drift M a.experiment.zero)

open UniqueCFT.Rigidity.Arc (scalar complexSeries)
variable {Λ : Type} [MeasurableSpace Λ] {g : Network.Table.Map Ω → Network.Table.Map Λ}
    {L : Λ → MvPowerSeries (Fin r) ℝ}

set_option maxHeartbeats 500000 in
theorem period_extension (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v) (hn : AnalyticAt ℝ N (o β))
    (hG : ∀ M, ∃ H : Matrix (Fin r) (Fin r) (Separated.Quotient a.drift M),
      Hᵀ = H ∧ H * a.measured M w.increment = (a.measured M w.increment)ᵀ * H ∧
      H.map (Separated.residue a.experiment.zero) = 1)
    (hA : ∀ M, ∃ D : Metric.Change (Fin r) (Separated.Quotient a.drift M),
      D.val.map (Separated.residue a.experiment.zero) = 1 ∧
      (∀ i j, Metric.feedback D (a.measured M w.increment) i j =
        (q M).value 0 (realRow b J P N i j)) ∧
      (∀ n (h : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n),
        ((along h ψ).mapMatrix (D.val * a.marker M)).mulVec (speed ψ) = speed ψ))
    (hg : AnalyticAt ℝ g (o β))
    (hL : ∀ M t, (q M).value 0 (fun x => g x t) =
      Separated.project a.drift M (QuotientRing.read a.drift M (L t))) :
    Selection.Scale.OneLoss (observation R b β J P N) ∧
    (∀ M, Nonempty (Test a.drift (observation R b β J P N)
      a.experiment.zero (Metric.setupGram s) M)) ∧
    ∃ Z : (Fin r → ℝ) → Network.Table.Map Λ, AnalyticAt ℝ Z 0 ∧ Z 0 = g (o β) ∧
      ∀ t, complexSeries (Fin r) (L t) - scalar (fun x => Z x t) ∈
        forceIdeal (fun i => complexSeries (Fin r) (a.drift i)) := by
  obtain ⟨ho,ht⟩ := packet_period R s a w b hβ hb hP hJ q hν hS hp hQ he hn hG hA
  obtain ⟨hj,hl⟩ := entry_readings R b hβ hb hP hJ q hg hL
  exact ⟨ho,ht,table_extension R b hβ hb hP hJ hg a.experiment.zero a.experiment.flat
    ho (discrete ht) hj hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic
