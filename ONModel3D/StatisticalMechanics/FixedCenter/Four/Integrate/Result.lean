module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate.Summation
import Mathlib.Tactic

/-! The signed estimate for one innovation under the final resampled law.
The index may denote either a forward or a reverse step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable {n : Flow (Side E)} {I : Finset E} {e : E} {ω x y : World N V E m}
variable [DecidableEq E] {i : Index E} {rev : Bool} {j : Fin m}
  {M : World N V E m → ℝ} {H : Snapshot N V E → ℝ}
variable [Fintype E] [Fintype V] [DecidableEq V]
variable {G : Graph N V E} {t : E → ℝ}

theorem bound (h : Resample.Valid G t m Δ C R) (a : Label.Test rev j i C R A M H)
    (hb : 0 < b) (hm : (m:ℝ)*Δ ≤ b) (hb' : b ≤ 1)
    (hsmall : b*C + 2*R ≤ 1/2) (hexp : Real.exp (Likelihood.L C K * (2*R)) ≤ 2) (hA : 0 ≤ A)
    (hs : Integrable (fun ω => H (now ω (Innovation.node rev j)) * Mesh.innovation rev j ω.2 i)
      (Resample.law G t m Δ C K R))
    (ht : Integrable (fun ω => |H (now ω (Innovation.node rev j))|) (Resample.law G t m Δ C K R))
    (hc : Integrable M (Resample.law G t m Δ C K R)) :
    |∫ ω, H (now ω (Innovation.node rev j)) * Mesh.innovation rev j ω.2 i
      ∂Resample.law G t m Δ C K R| ≤
    Δ * (Likelihood.L C K * (∫ ω, |H (now ω (Innovation.node rev j))| ∂Resample.law G t m Δ C K R) +
      (16*A*Real.exp (-(R^2/(32*b)))/R) * ∫ ω, M ω ∂Resample.law G t m Δ C K R) := by
  refine of_product h hs ht hc ?_
  rintro ⟨n,I⟩
  exact Label.product_bound G t n I a h.size hm hb' h.radius hsmall hexp hb hA h.cutoff
    (integrable_part h hs (n,I)) (integrable_part h ht (n,I)) (integrable_part h hc (n,I))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate
end
