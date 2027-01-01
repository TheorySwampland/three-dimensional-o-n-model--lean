module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Variation
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! A fixed-volume bound on the whole real germ. The body, chart dynamics, and test exponent may all vary at the observation parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)
open Physical.TreeLaw (gross)
open Pairing (exponent)

variable {κ : Type} {F : Frame κ} {η θ a b : Wide} {B : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t L δ δ₀ c₀ : ℝ} {U X : Finset Site}
    (ha : η.val < a.val) (hab : a.val < b.val) (hb : b.val < θ.val)

variable {Ω J V : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype V] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → J → Law V}
    {q : Law (J → V)} {g : (J → V) → ℝ}

def trial_cost (B δ₀ : ℝ) (b θ : Wide) (A L : ℝ) :=
  let e := Acceleration.Start.factor B (θ.val-b.val)
  let f := exp θ.val*seedCost A L
  2*(δ₀⁻¹*(2*(2*(exp (4*e)*f^2*(2*e))))^2)

def trial_limit (B δ₀ : ℝ) (b θ : Wide) (A L : ℝ) (n m : ℕ) :=
  (4*8*1*exp b.val*((3:ℝ)/2)^n / 4)*trial_cost B δ₀ b θ A L ^ m

theorem trial_bound
    (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (h : ∀ a i w f, N.eval _ ((record P).run a i w) (N.pre forget measurable_forget f) =
      N.eval _ (G.record.run a i (forget w)) f)
    (hE : (G.record.tighten ha (hab.trans hb)).Decoupled R c₀ μ Q g)
    (hq : Base μ Q q δ₀) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (hu : U ⊆ Z₀.zone) (hx : X ⊆ Z₀.zone) (ht : Z₀.Disk δ L) (hz : |t| < δ)
    (hc : TrialFee Z₀ b₀ P ha hab hb δ₀ L t) :
    ‖trialRead Z₀ b₀ z P R (ha.trans hab) hb U t X‖ ≤
      trial_limit (B+K) δ₀ b θ (∑ i, ‖b₀.column i‖) L Z₀.zone.card X.card := by
  have hδ := hq.positive
  have hm := q.mean_nonneg fun i => (hg i).1
  have hχ := (exponent_range F hE.width hE.positive).1.le
  have h₁ : (q.mean g)^(exponent F a c₀) ≤ 1 :=
    (Real.rpow_le_rpow hm (q.mean_le fun i => (hg i).2) hχ).trans_eq (Real.one_rpow _)
  have h₂ : exp (2*charge (B+K) δ₀ a b*|t| * Z₀.zone.card) ≤ (3/2:ℝ)^Z₀.zone.card := by
    rw [mul_comm,Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hc.forward _
  refine (trial_price Z₀ b₀ z P G R ha hab hb d h hE hq hg hu hx ht hz hc).trans ?_
  unfold trial_limit
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg
    (mul_nonneg zero_le_two (mul_nonneg (inv_pos.mpr hδ).le (sq_nonneg _))) _)
  unfold gross
  gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
