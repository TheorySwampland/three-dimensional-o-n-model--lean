module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Deep

/-! Attach the crossing price and the finite ledger to the ordered
posterior exploration. Both the initial ring and every middle ring
use one set of constants and one family of raw hits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open MeasureTheory StatisticalMechanics
open Frontier (Layout Batch Children Bounded)
open Shield.Tree (Grid Balls Density arity expense)
open Ledger (Register Stamp)
open March (Zone Band)
open scoped Classical

structure Budget {T E : Type} [MetricSpace E] (B : Balls T E)
    [Fintype T] (G : Grid E) (m : ℕ) (M D ρ α θ q : ℝ) : Prop where
  count : Density B m M D
  small : (M+1)*ρ + arity G*α^2 ≤ α
  rate : Sweep.Rate (2^m) θ D ρ q
  positive : 0 ≤ α

variable {T E W U : Type} [Fintype T] [MetricSpace E] {B : Balls T E} {G : Grid E}
    {Z : Zone B} {L : Layout T} {m n h : ℕ} {M D ρ α θ q R r l : ℝ}
    [DecidableEq U] {H : ℕ → Stamp E U}

def census (c : Budget B G m M D ρ α θ q) (b : Band Z L m n h R r l)
    (hr : 0 ≤ R) (ok : Finset T → Prop) :
    Sweep.Census (2^m) D ρ (expense G R r α h) ok := by
  refine Tree.census c.count c.rate.positive.le c.positive c.rate.width
    c.small b.radius hr Z.z (n+1) h ok

variable [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {A : Type} {a : Pattern 2 Λ × W → A}
    {P : Panel T W} {V : T → Probe Λ W} {w : Weight Λ W}
    {F F' : Evidence W} {x y : Pattern 2 Λ × W} {i : T}

theorem Screen.inner (s : Screen Z L R l P V w F F' x y θ a)
    (c : Budget B G m M D ρ α θ q) (b : Band Z L m n h R r l)
    (hr : 0 ≤ R) (hg : Register H B L m D) (hm : March.Middle Z L H i r R h)
    (hj : ∀ i, Bounded ((V i).hit θ)) :
    Sweep.Runs (census c b hr (Children L i)).fail (hits V θ) a θ
      (w.posterior F x) (w.posterior F' y) :=
  (s.history c.rate.threshold hj).inner b hg c.count hm G

theorem Screen.outer (s : Screen Z L R l P V w F F' x y θ a)
    (c : Budget B G m M D ρ α θ q) (b : Band Z L m n h R r l)
    (hr : 0 ≤ R) (hg : Register H B L m D)
    (hx : (H 0).horizon ≤ (H 0).ratio * (((h+1:ℕ):ℝ)*r))
    (hj : ∀ i, Bounded ((V i).hit θ)) :
    Sweep.Runs (census c b hr (Batch L 0)).fail (hits V θ) a θ
      (w.posterior F x) (w.posterior F' y) :=
  (s.history c.rate.threshold hj).outer b hg c.count (Nat.zero_le _) (fun _ _ => Nat.zero_le _) hx G

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
