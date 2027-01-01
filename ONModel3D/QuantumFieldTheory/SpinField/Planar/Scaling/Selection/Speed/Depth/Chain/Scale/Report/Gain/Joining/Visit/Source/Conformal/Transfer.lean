module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Agreement

/-! Word identities holding in every separated jet hold simultaneously at all nearby real stationary points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}
    (y : Survey u o η)
    {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}

open QFTInfra.Foundation (Point Config)
open Mark (moment)
open Short.Free (Fields)
open Letter.Period.Separated (Quotient project)

variable {n : ℕ} {ξ : Fin r → ℝ} (c : Fin n → Fin 2)
    {x : Config 2 n} (d : Fin n → Spacing)

set_option maxHeartbeats 550000
set_option maxRecDepth 4096

def Tracks (ξ : Fin r → ℝ) : Prop :=
  ∀ w t : Family, Mark.Interior w → Mark.Interior t →
    (∀ M : ℕ, moment (J := Letter.Period.Separated.Quotient a.drift M) (u.jet M) w = moment (J := Letter.Period.Separated.Quotient a.drift M) (u.jet M) t) →
      y.standard w ξ = y.standard t ξ

theorem tracks (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∀ᶠ z in 𝓝 0, (fun i => g i z) = 0 → y.Tracks z := by
  let L := {p : Family × Family // Mark.Interior p.1 ∧ Mark.Interior p.2 ∧
    ∀ M : ℕ, moment (J := Letter.Period.Separated.Quotient a.drift M) (u.jet M) p.1 = moment (J := Letter.Period.Separated.Quotient a.drift M) (u.jet M) p.2}
  let k (p : L) := moment u.form p.val.1
  let f (p : L) := y.standard p.val.1
  let h (p : L) := y.standard p.val.2
  have hf (p : L) : Realizes a.drift (k p) (f p) :=
    y.standard_class _ p.property.1
  have hh (p : L) : Realizes a.drift (k p) (h p) := by
    refine Realizes.of_sample (y.standard_domain.self_of_nhds p.val.2) fun M => ?_
    exact ((u.reduced M).moment p.val.1).trans ((p.property.2.2 M).trans
      (y.standard_sample M p.val.2 p.property.2.1.2).symm)
  have ha : ∀ᶠ z in 𝓝 0, ∀ p : L, AnalyticAt ℝ (f p) z ∧ AnalyticAt ℝ (h p) z :=
    y.standard_domain.mono fun z hz p => ⟨hz _,hz _⟩
  filter_upwards [Grade.identity hi hg a.experiment.zero hf hh ha] with z hz hv w t hw ht he
  exact hz hv ⟨(w,t),hw,ht,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
