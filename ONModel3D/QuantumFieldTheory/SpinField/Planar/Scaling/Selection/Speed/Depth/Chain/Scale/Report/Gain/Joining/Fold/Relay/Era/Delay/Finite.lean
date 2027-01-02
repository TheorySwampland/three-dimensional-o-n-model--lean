module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Delay.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Project.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Arm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Recover the finite renewal inequality on unit inputs from the actual measured high table and the word-specific reading times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Delay

open Filter Asymptotics Finset Meet Network Selection.Path Selection.Path.Series
open Real (exp)
open scoped Classical Topology

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {w J : ℕ → ℝ} {b D M s k j : ℕ}
    {K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}

open Lag.Axis (fee)
open WordJet

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) (u : Flow.Wide)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Family ℕ X (Meet.Resolvent.Sequence (X × (E →L[ℝ] ℝ))))
    (p : Family ℕ X (Table.Map F.Tone))
    (U : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) (d : ℕ → ℕ)

variable {Ω : Type} [Fintype Ω] {S : System Ω κ}
    {β R₀ : ℝ} {Z : Ω → Direction} {n : ℕ} {Y : Lag.Band.Field κ}


local notation "j₀" => depth w D s
local notation "m₀" => 2*depth w b s
local notation "θ₀" => Lag.Clock.sample R p s k
local notation "δ₀" => w s^(M+2)
local notation "T₀" => fun i => arm S β (S.outside n i) n

variable {ρ σ : ℝ}

set_option maxHeartbeats 2200000
set_option maxRecDepth 6144

theorem finite (x y : X) (a : ι) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hσ : 0 < σ) (hρ : 0 < ρ) (hr : ρ < 1)
    (hw : 0 < w s) (hw' : w s ≤ 1)
    (hD : exp (-1*j₀) ≤ δ₀) (ht : ρ^m₀ ≤ δ₀)
    (hA : exp (4*σ*j₀)*w s ≤ exp 1) (hm : m₀ ≤ n) (hd : ((m₀:ℕ):ℝ) ≤ exp (4*σ*j₀))
    (hc : Window.Close w J K b F.long k (M+2) D s)
    (hv : Compared S β R₀ Z n j₀ k F Y)
    (h : ∀ i q c, K i j₀ s q (fun _ => x) y c = ∑ z, B.fold (c,z)*Y j₀ i z q)
    (he : ∀ i, Estimate S β R₀ (S.outside n i) Z n k ρ (exp (4*σ*j₀)))
    (hM : Timed B u R p w b s k M x S β n)
    (hW : ∀ l < m₀, ∀ i c, AnalyticAt ℝ (Reconcile.timed B u l i c ∘ θ₀) 0)
    (hp : Projected B u R p w b s k M x a) :
    |rawColumn w J K 0 s k (fun _ => x) y a -
      Lag.Clock.actualArms B u R p (rawColumn w J K) (depth w b) s k x y a| ≤
      Project.cost B k ρ * exp 1^2 * w s^M := by
  have hu := original_bound B x y hx hy hD hc hv hm h
  have ha : 1 ≤ exp (4*σ*j₀) := Real.one_le_exp_iff.mpr (by positivity)
  have hz := Project.result B a (measured B u R p s k x) (projected B u R p s k x a)
    (original w J K F.long s x y) hm hd ha (pow_nonneg hw.le _)
    ((pow_le_one₀ hw.le hw').trans ha) hρ.le hr ht he hM
    (fun l hl q _ c => Reconcile.Projection.arm B u θ₀ l (hW l hl) a c q x) hp hu
  rw [expand] at hz
  change |rawColumn w J K (0*F.long) s k (fun _ => x) y a - _| ≤ _ at hz
  rw [zero_mul] at hz
  exact hz.trans (Window.spend hw.le (Real.exp_pos _).le (Project.cost_nonneg B k hr) hA M)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Delay
end
