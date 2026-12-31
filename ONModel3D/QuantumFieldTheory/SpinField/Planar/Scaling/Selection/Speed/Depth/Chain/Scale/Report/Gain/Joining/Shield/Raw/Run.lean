module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Inspect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March.Record

/-! Realize a sweep on the posterior of each endpoint. A local
replacement proves the active branch, and conditional factorization
on the final cut proves the terminal branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open scoped Classical ENNReal ProbabilityTheory

variable {W : Type} {Λ : Finset Site}

open Function
open Sweep (State Status start exposed)
variable {T : Type} [Fintype T] {i j : T} {s : State T} {v : Status}
    {x y x' y' : (Pattern 2 Λ × W)} {D F : Evidence W}

open Frontier (Bounded Layout Compare)
open March (Zone Next Legal Separate Inside Closed)
open Shield.Tree (Balls)

variable [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {P : Panel T W} {a b : (Pattern 2 Λ × W)} {θ : ℝ} {w : Weight Λ W}
    {V : T → Probe Λ W} {L : Layout T} {R l : ℝ}
    {E A : Type} [MetricSpace E] {B : Balls T E} {Z : Zone B} {u : (Pattern 2 Λ × W) → A}

structure Screen (Z : Zone B) (L : Layout T) (R l : ℝ) (P : Panel T W)
    (V : T → Probe Λ W) (w : Weight Λ W) (D F : Evidence W) (a b : (Pattern 2 Λ × W)) (θ : ℝ)
    (u : (Pattern 2 Λ × W) → A) : Prop where
  reveals : ∀ i, (V i).wall.Adds (P.all i)
  more : ∀ s x y, Pair P (hits V θ) D F a b s x y → Legal Z R s → Separate L s →
    ∀ i, Next Z s i → l < dist Z.z (B.center i) →
    Nonempty (Ready P D F s x y i V w)
  endgame : ∀ s x y, Pair P (hits V θ) D F a b s x y → Legal Z R s → Separate L s →
    Closed Z s → (∀ z, dist Z.z z ≤ l → Inside Z s z) →
    Compare (w.posterior (P.stage D s) x) (w.posterior (P.stage F s) y) u 0

def Screen.history (h : Screen Z L R l P V w D F a b θ u)
    (hθ : 0 ≤ θ) (hj : ∀ i, Bounded ((V i).hit θ)) :
    March.History Z L R l (hits V θ) u θ (w.posterior D a) (w.posterior F b) where
  live := live P (hits V θ) w D F a b
  initial := live_start _ _ _ _ _ _ _
  seen := by
    rintro s μ ν ⟨x,y,hxy,rfl,rfl⟩
    exact hxy.seen (exposes h.reveals θ) w
  more := by
    rintro s μ ν _ _ ⟨x,y,hxy,rfl,rfl⟩ hl hs i hi hd
    obtain ⟨r⟩ := h.more s x y hxy hl hs i hi hd
    exact r.inspect hθ (hj i) (exposes h.reveals θ) hxy hi.fresh
  done := by
    rintro s μ ν _ _ ⟨x,y,hxy,rfl,rfl⟩ hl hs hc hd
    exact h.endgame s x y hxy hl hs hc hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
