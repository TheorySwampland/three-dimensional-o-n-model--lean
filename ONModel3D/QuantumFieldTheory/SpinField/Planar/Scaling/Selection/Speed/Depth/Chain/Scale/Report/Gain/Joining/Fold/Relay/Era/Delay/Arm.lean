module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Delay.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Delay.Unit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Express the finite sum with its exact lower-end delays, after evaluating both timed templates on the same path. -/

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

def projected (s k : ℕ) (x : X) (a : ι) (l : ℕ) (c : ι) (q : ℕ) :=
  jetValue (Lag.Clock.arm B u l a c ∘ Lag.Clock.sample R p s k) q x

def measured (s k : ℕ) (x : X) (l q : ℕ) (a c : κ) :=
  jetValue (Reconcile.timed B u l a c ∘ Lag.Clock.sample R p s k) q x

theorem expand (x y : X) (a : ι) :
    recent (projected B u R p s k x a) (original w J K F.long s x y) m₀ k =
      Lag.Clock.actualArms B u R p (rawColumn w J K) (depth w b) s k x y a := by
  simp only [recent,projected,original,Lag.Clock.actualArms,Nat.succ_mul]

/-- At this stage no interchange modulo drift has taken place. -/
def Projected (w : ℕ → ℝ) (b s k M : ℕ) (x : X) (a : ι) : Prop :=
  ∀ l < 2*depth w b s, ∀ q ≤ k, ∀ c,
    |(∑ d, projected B u R p s k x a l d q * B.fold (d,c)) -
      ∑ i, B.fold (a,i) * measured B u R p s k x l q i c| ≤ w s^(M+2)

def Timed (w : ℕ → ℝ) (b s k M : ℕ) (x : X)
    (S : System Ω κ) (β : ℝ) (n : ℕ) : Prop :=
  ∀ l < 2*depth w b s, ∀ q ≤ k, ∀ i c,
    |arm S β (S.outside n i) n l c q - measured B u R p s k x l q i c| ≤ w s^(M+2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Delay
end
