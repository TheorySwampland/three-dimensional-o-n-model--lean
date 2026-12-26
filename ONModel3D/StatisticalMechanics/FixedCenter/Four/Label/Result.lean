module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Single
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Marginal
import Mathlib.Tactic

/-! Signed forward and backward integration by parts for a prescribed
terminal flow and marked set. The Gaussian draw used for the calculation is
chosen by membership of the edge in that set. -/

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
variable [Fintype E] [Fintype V] [DecidableEq V]

theorem product_bound (G : Graph N V E) (t : E → ℝ) (n : Flow (Side E)) (I : Finset E)
    (a : Test rev j i C R A M H)
    (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b) (hb : b ≤ 1) (hR : 0 < R)
    (hsmall : b*C + 2*R ≤ 1/2) (hexp : Real.exp (Likelihood.L C K * (2*R)) ≤ 2)
    (hb' : 0 < b) (hA : 0 ≤ A) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (hs : Integrable (fun p => H (now (Fill.replaceWorld G I p.1 p.2) (Innovation.node rev j)) *
        Mesh.innovation rev j (Fill.replaceWorld G I p.1 p.2).2 i * density G Δ C K R t n I p.1 p.2)
      ((G.law m Δ).prod (Fill.freshWorld G m Δ)))
    (ht : Integrable (fun p => |H (now (Fill.replaceWorld G I p.1 p.2) (Innovation.node rev j))| *
        density G Δ C K R t n I p.1 p.2)
      ((G.law m Δ).prod (Fill.freshWorld G m Δ)))
    (hc : Integrable (fun p => M (Fill.replaceWorld G I p.1 p.2) * density G Δ C K R t n I p.1 p.2)
      ((G.law m Δ).prod (Fill.freshWorld G m Δ))) :
    |∫ p, H (now (Fill.replaceWorld G I p.1 p.2) (Innovation.node rev j)) *
        Mesh.innovation rev j (Fill.replaceWorld G I p.1 p.2).2 i * density G Δ C K R t n I p.1 p.2
      ∂(G.law m Δ).prod (Fill.freshWorld G m Δ)| ≤
    Δ * (Likelihood.L C K * (∫ p, |H (now (Fill.replaceWorld G I p.1 p.2) (Innovation.node rev j))| *
        density G Δ C K R t n I p.1 p.2
      ∂(G.law m Δ).prod (Fill.freshWorld G m Δ)) +
      (16*A*Real.exp (-(R^2/(32*b)))/R) * ∫ p, M (Fill.replaceWorld G I p.1 p.2) * density G Δ C K R t n I p.1 p.2
        ∂(G.law m Δ).prod (Fill.freshWorld G m Δ)) := by
  by_cases hi : i.1.1.1 ∈ I
  · refine average_right hs ht hc ?_
    intro x hx hy hz
    refine average_right (μ := Fill.fresh G) (ν := Mesh.law m (Index E) Δ) hx hy hz ?_
    intro q hu hv hw
    exact single (S := fun W => Fill.replaceWorld G I x (q,W))
      (D := fun W => density G Δ C K R t n I x (q,W)) (M := M) (H := H)
      (fun W => local_marked G t n x (q,W) hi a hΔ hR)
      (fun W => innovation_new G rev j x (q,W) hi) hΔ hb' hm hR hA hκ hu hv hw
  refine average_left hs ht hc ?_
  intro y hx hy hz
  refine average_right (μ := G.pool) (ν := Mesh.law m (Index E) Δ) hx hy hz ?_
  intro q hu hv hw
  exact single (S := fun W => Fill.replaceWorld G I (q,W) y)
    (D := fun W => density G Δ C K R t n I (q,W) y) (M := M) (H := H)
    (fun W => local_old G t n (q,W) y hi a hΔ hm hb hR hsmall hexp)
    (fun W => innovation_old G rev j (q,W) y hi) hΔ hb' hm hR hA hκ hu hv hw

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end
