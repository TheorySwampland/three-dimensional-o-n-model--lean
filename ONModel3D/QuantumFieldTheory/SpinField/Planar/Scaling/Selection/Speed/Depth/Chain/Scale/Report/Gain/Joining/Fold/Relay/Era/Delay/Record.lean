module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Delay.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Record the finite physical system before projection. Its exterior, transfer arms, and raw insertion all use one law. -/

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


variable {g : Filter ℕ} {ρ σ : ℝ}

set_option maxHeartbeats 2800000
set_option maxRecDepth 6144

def Recorded (w : ℕ → ℝ) (K : ℕ → ℕ → Family ℕ X (Flow.Column X (ι → ℝ)))
    (ρ σ : ℝ) (b D d k M s : ℕ) (x y : X) : Prop :=
  let j := depth w D s
  ∃ n, Lag.Band.Cut F d j 0 n ∧
    ∃ (Ω : Type) (_ : Fintype Ω) (S : System Ω κ) (β R₀ : ℝ) (Z : Ω → Direction)
      (Y : Lag.Band.Field κ),
      Compared S β R₀ Z n j k F Y ∧
      (∀ i q c, K i j s q (fun _ => x) y c = ∑ z, B.fold (c,z)*Y j i z q) ∧
      (∀ i, Estimate S β R₀ (S.outside n i) Z n k ρ (exp (4*σ*j))) ∧
      Timed B u R p w b s k M x S β n

theorem restore {d : ℕ} (x y : X) (a : ι) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hσ : 0 < σ) (hρ : 0 < ρ) (hr : ρ < 1)
    (hw : 0 < w s) (hw' : w s ≤ 1)
    (hD : exp (-1*depth w D s) ≤ w s^(M+2)) (ht : ρ^(2*depth w b s) ≤ w s^(M+2))
    (hA : exp (4*σ*depth w D s)*w s ≤ exp 1)
    (hm : ∀ n, Lag.Band.Cut F d (depth w D s) 0 n →
      2*depth w b s ≤ n ∧ ((2*depth w b s : ℕ):ℝ) ≤ exp (4*σ*depth w D s))
    (hc : Window.Close w J K b F.long k (M+2) D s)
    (hv : Recorded B u R p w K ρ σ b D d k M s x y)
    (hW : ∀ l < 2*depth w b s, ∀ i c, AnalyticAt ℝ
      (Reconcile.timed B u l i c ∘ Lag.Clock.sample R p s k) 0)
    (hp : Projected B u R p w b s k M x a) :
    |rawColumn w J K 0 s k (fun _ => x) y a -
      Lag.Clock.actualArms B u R p (rawColumn w J K) (depth w b) s k x y a| ≤
      Project.cost B k ρ * exp 1^2 * ‖w s^M‖ := by
  obtain ⟨n,hcut,Ω,hΩ,S,β,R₀,Z,Y,hy₀,h,he,hM⟩ := hv
  obtain ⟨hm₁,hm₂⟩ := hm n hcut
  rw [Real.norm_of_nonneg (pow_nonneg hw.le M)]
  exact finite B u R p x y a hx hy hσ hρ hr hw hw' hD ht hA hm₁ hm₂ hc hy₀ h he hM hW hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Delay
end
