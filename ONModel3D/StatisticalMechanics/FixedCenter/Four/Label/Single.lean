module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Original
import Mathlib.Tactic

/-! After fixing both bases and the unused Gaussian draw, the output
estimate involves the innovation of exactly one source column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable {n : Flow (Side E)} {I : Finset E} {e : E} {ω x y : World N V E m}
variable [DecidableEq E] {i : Index E} {rev : Bool} {j : Fin m}
  {M : World N V E m → ℝ} {H : Snapshot N V E → ℝ}

theorem single [Fintype E]
    {S : Mesh.Sample m (Index E) → World N V E m} {D : Mesh.Sample m (Index E) → ℝ}
    (hl : ∀ W, Clip.Local rev j i R (Likelihood.L C K) A D
      (fun V => M (S V)) (fun V => H (now (S V) (Innovation.node rev j))) W)
    (hi : ∀ W, Mesh.innovation rev j (S W).2 i = Mesh.innovation rev j W i)
    (hΔ : 0 < Δ) (hb : 0 < b) (hm : (m:ℝ)*Δ ≤ b) (hR : 0 < R)
    (hA : 0 ≤ A) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hs : Integrable (fun W => H (now (S W) (Innovation.node rev j)) *
      Mesh.innovation rev j (S W).2 i * D W) (Mesh.law m (Index E) Δ))
    (ht : Integrable (fun W => |H (now (S W) (Innovation.node rev j))| *
      D W) (Mesh.law m (Index E) Δ))
    (hc : Integrable (fun W => M (S W) * D W) (Mesh.law m (Index E) Δ)) :
    |∫ W, H (now (S W) (Innovation.node rev j)) * Mesh.innovation rev j (S W).2 i *
      D W ∂Mesh.law m (Index E) Δ| ≤
    Δ * (Likelihood.L C K * (∫ W, |H (now (S W) (Innovation.node rev j))| *
      D W ∂Mesh.law m (Index E) Δ) +
      (16*A*Real.exp (-(R^2/(32*b)))/R) * ∫ W, M (S W) * D W ∂Mesh.law m (Index E) Δ) := by
  have he (W) : H (now (S W) (Innovation.node rev j)) * Mesh.innovation rev j (S W).2 i *
      D W = H (now (S W) (Innovation.node rev j)) * D W * Mesh.innovation rev j W i := by
    rw [hi,mul_right_comm]
  simp only [he] at hs ⊢
  exact Clip.bound_of_integrable (ae_of_all _ hl) hΔ hb hm hR hA hκ hs ht hc

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end
