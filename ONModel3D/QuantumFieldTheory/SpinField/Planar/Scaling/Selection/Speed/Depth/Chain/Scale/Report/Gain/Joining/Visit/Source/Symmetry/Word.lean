module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Charge

/-! A single stationary neighborhood carries the signed color identity at every arity. -/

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

open Recovery.Letter.Restart.Symmetry (Spin)
open Mark (moment word)
open QFTInfra.Foundation (Config)
open Short.Free (permute factor sign_word)

set_option maxHeartbeats 450000
set_option maxRecDepth 4096

def signs (ρ : Recovery.Letter.Restart.Symmetry.Spin) (w : Family) := ∏ i, ρ.sign (w.2 i).pin.2.2

theorem signs_factor (J : Type) [CommRing J] [Algebra ℝ J]
    (ρ : Recovery.Letter.Restart.Symmetry.Spin) (w : Family) :
    signs ρ w • (1 : J) = factor J ρ w := by
  rw [Algebra.smul_def,mul_one,signs,map_prod]
  rfl

theorem signed_sample (M : ℕ) (ρ : Recovery.Letter.Restart.Symmetry.Spin) (w : Family) :
    Germ.sample a.drift M (fun z => signs ρ w * moment (y.lifted z) (permute ρ w)) =
      moment (u.jet M) w := by
  rw [Germ.sample_mul _ _ (f := fun _ => signs ρ w)
    (g := fun z => moment (y.lifted z) (permute ρ w)) analyticAt_const
    (y.physical.analytic.self_of_nhds _),Germ.sample_const,y.lifted_sample]
  erw [signs_factor (Letter.Period.Separated.Quotient a.drift M) ρ w]
  rw [Short.Free.Fields.jet,Short.Free.Fields.read,Short.Free.functional_word,
    Short.Free.functional_word]
  exact (Short.Free.value_signed a M (J := Letter.Period.Separated.Quotient a.drift M)
    (Letter.Period.Separated.project a.drift M) (u.charge M) _ u.spectrum u.seed
    u.prepared.available (u.prepared.lower.trans u.prepared.upper) ρ w).symm

theorem signed_class (ρ : Recovery.Letter.Restart.Symmetry.Spin) (w : Family) :
    Realizes a.drift (moment u.form w)
      (fun z => signs ρ w * moment (y.lifted z) (permute ρ w)) := by
  refine Realizes.of_sample (analyticAt_const.mul (y.physical.analytic.self_of_nhds _)) ?_
  intro M
  exact ((u.reduced M).moment w).trans (y.signed_sample M ρ w).symm

theorem signed_words (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∀ᶠ z in 𝓝 0, (fun i => g i z) = 0 → ∀ ρ : Recovery.Letter.Restart.Symmetry.Spin, ∀ w : Family,
      moment (y.lifted z) w = signs ρ w * moment (y.lifted z) (permute ρ w) := by
  let f (v : Recovery.Letter.Restart.Symmetry.Spin × Family) z := moment (y.lifted z) v.2
  let h (v : Recovery.Letter.Restart.Symmetry.Spin × Family) z := signs v.1 v.2 * moment (y.lifted z) (permute v.1 v.2)
  have ha : ∀ᶠ z in 𝓝 0, ∀ v, AnalyticAt ℝ (f v) z ∧ AnalyticAt ℝ (h v) z := by
    filter_upwards [y.physical.analytic] with z hz v
    exact ⟨hz _,analyticAt_const.mul (hz _)⟩
  let k := fun v : Recovery.Letter.Restart.Symmetry.Spin × Family => moment u.form v.2
  have hf (v) : Realizes a.drift (k v) (f v) := y.physical.realizes v.2
  have hh (v) : Realizes a.drift (k v) (h v) := y.signed_class v.1 v.2
  filter_upwards [Grade.identity hi hg a.experiment.zero hf hh ha] with z hz hv ρ w
  exact hz hv (ρ,w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey
end
