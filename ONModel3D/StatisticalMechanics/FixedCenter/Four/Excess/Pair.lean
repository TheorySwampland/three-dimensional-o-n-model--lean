module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess.Integrable
import Mathlib.Tactic

/-! A branch consists of the real and imaginary components of one field.
Add their signed estimates only after integrating each component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess

open MeasureTheory Finset Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b C K R s θ : ℝ}
  {q : Base N V E} {ω : World N V E m} {z z' : Snapshot N V E}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {a t : E → ℝ}

variable (w : Difference.Window b (2*C) R) (G : Graph N V E) (a : E → ℝ)
  {ν : Measure (World N V E (2*n))} [IsProbabilityMeasure ν]
  (h : Balance.Support (2*C) R ν) (hn : 0 < n)
  (rev : Bool) {j : Fin (2*n)} (hj : j ∈ Ito.later n)

include w hn hj

theorem largeTerm_eq {ω : World N V E (2*n)}
    (hw : ω ∈ Balance.box N V E (2*n) (2*C) R) (i : Side E) :
    Balance.largeTerm G a b rev j i ω =
      ∑ l, signed G a b C R (Ito.time b n (Balance.node rev j)) rev j i l ω := by
  have hs := Balance.node_time w.hb hn hj rev
  have hz := Balance.snapshot_mem hw (Balance.node_le rev j)
  simp only [signed,high_eq w G a hs hz,Balance.largeTerm]
  split_ifs <;> simp

include h

theorem pair (i : Side E)
    (hp : ∀ l, |∫ ω, signed G a b C R (Ito.time b n (Balance.node rev j)) rev j i l ω ∂ν| ≤
      Ito.size b n * ((∫ ω, Difference.cost G a b (Ito.time b n (Balance.node rev j))
        (now ω (Balance.node rev j)) i ∂ν) / 524288 + 8 * η b R * (1+C))) :
    |∫ ω, Balance.largeTerm G a b rev j i ω ∂ν| ≤
      Ito.size b n * ((∫ ω, Difference.cost G a b (Ito.time b n (Balance.node rev j))
        (now ω (Balance.node rev j)) i ∂ν) / 262144 + 16 * η b R * (1+C)) := by
  have hs := Balance.node_time w.hb hn hj rev
  have he : Balance.largeTerm G a b rev j i =ᵐ[ν]
      (fun ω => ∑ l, signed G a b C R (Ito.time b n (Balance.node rev j)) rev j i l ω) :=
    h.ae.mono fun _ hw => largeTerm_eq w G a hn rev hj hw i
  rw [integral_congr_ae he,integral_finsetSum _ (fun l _ =>
    integrable_signed w G a h hs rev j i l),Fin.sum_univ_two]
  exact (abs_add_le _ _).trans ((add_le_add (hp 0) (hp 1)).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Excess
end
