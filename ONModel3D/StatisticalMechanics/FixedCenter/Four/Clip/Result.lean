module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Average
import Mathlib.Tactic

/-! Forward and reverse clipping estimate after averaging over the remaining
coordinates. Only the weighted count needs an integrability hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

open Finset
variable {ι : Type} {m : ℕ} {Δ b K L A : ℝ}
variable [DecidableEq ι] {rev : Bool} {j : Fin m} {i : ι}
  {D M H : Sample m ι → ℝ} {W : Sample m ι}

theorem integrable [Fintype ι]
    (a : ∀ᵐ W ∂law m ι Δ, Local rev j i K L A D M H W) (hK : 0 < K)
    (hd : Measurable D) (hh : Measurable H)
    (hc : Integrable (fun W => M W * D W) (law m ι Δ)) :
    Integrable (fun W => H W * D W * innovation rev j W i) (law m ι Δ) ∧
    Integrable (fun W => |H W| * D W) (law m ι Δ) := by
  refine ⟨(hc.const_mul (2*K)).mono' (((hh.mul hd).mul
    (continuous_innovation rev j i).measurable).aestronglyMeasurable) ?_,
    hc.mono' ((hh.abs.mul hd).aestronglyMeasurable) ?_⟩
  · exact a.mono (fun _ h => h.abs_signed hK)
  exact a.mono (fun _ h => h.abs_score hK)

theorem bound_of_integrable [Fintype ι]
    (a : ∀ᵐ W ∂law m ι Δ, Local rev j i K L A D M H W)
    (hΔ : 0 < Δ) (hb : 0 < b) (hm : (m:ℝ)*Δ ≤ b) (hK : 0 < K) (hA : 0 ≤ A)
    (hκ : 1/2 ≤ κ m Δ K)
    (hs : Integrable (fun W => H W * D W * innovation rev j W i) (law m ι Δ))
    (ht : Integrable (fun W => |H W| * D W) (law m ι Δ))
    (hc : Integrable (fun W => M W * D W) (law m ι Δ)) :
    |∫ W, H W * D W * innovation rev j W i ∂law m ι Δ| ≤
      Δ * (L * (∫ W, |H W| * D W ∂law m ι Δ) +
        (16*A*Real.exp (-(K^2/(32*b)))/K) * ∫ W, M W * D W ∂law m ι Δ) := by
  rw [integral_splice i hs,integral_splice i ht,integral_splice i hc]
  exact average (integrable_splice i hs) (integrable_splice i ht) (integrable_splice i hc)
    (a.mono (fun _ h => h.bound hΔ hb hm hK hA hκ))

theorem bound [Fintype ι]
    (a : ∀ᵐ W ∂law m ι Δ, Local rev j i K L A D M H W)
    (hΔ : 0 < Δ) (hb : 0 < b) (hm : (m:ℝ)*Δ ≤ b) (hK : 0 < K) (hA : 0 ≤ A)
    (hκ : 1/2 ≤ κ m Δ K) (hd : Measurable D) (hh : Measurable H)
    (hc : Integrable (fun W => M W * D W) (law m ι Δ)) :
    |∫ W, H W * D W * innovation rev j W i ∂law m ι Δ| ≤
      Δ * (L * (∫ W, |H W| * D W ∂law m ι Δ) +
        (16*A*Real.exp (-(K^2/(32*b)))/K) * ∫ W, M W * D W ∂law m ι Δ) := by
  obtain ⟨hs,ht⟩ := integrable a hK hd hh hc
  exact bound_of_integrable a hΔ hb hm hK hA hκ hs ht hc

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end
