module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange.Trial

/-! The transfer in centerstep/move.md (4) starts from the gain of the
original graph. Its endpoint uses the replacement test in the common tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange

open Filter MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane (localRatio)
open Large (prismMap uniform side torusGain)
open Moderate (planar)
open Moderate.Coupling (Distinct)
open Five.Exchange (Cost expect)
open Five.Closure (p slack scale)
open Closure (power)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {D : ℝ}

def Pair (A : Cost N D) (u v : E → V) (J s : E → ℝ) (l : ℕ) (t B : ℝ)
    (a b a' b' : Fin N) : Prop :=
  p * 4^l * Large.gain u v J a b (exchange u v J) s ≤
  expect (exchange u v J) (localRatio a' b' u v J 0 s)
    (fun σ => A.replacement u v J s l t (fun i => planar a b (σ i))) + B

def Transfers (β : ℝ) (i j : Fin N) (A : Cost N (6*β)) : Prop :=
  ∃ C > (0:ℝ), ∃ T > (0:ℝ), ∀ t : ℝ, 0 < t → t < T → ∀ l : ℕ, scale l t ≤ 1 →
    ∀ᶠ k in atTop, ∀ᶠ a in atTop,
      let n := side a
      let M := side k
      let P := prismMap n M
      let w := scale l t
      ∀ z y z' y' : Fin N, Distinct z y z' y' →
        Pair A Prod.fst (Large.target P) (fun _ => β) (fun e => t * uniform e) l t
          (slack * torusGain β P i j (fun e => w * uniform e) + C*t^power*(n * M^2))
            z y z' y'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Exchange
end
