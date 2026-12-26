module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Snapshot
import Mathlib.Tactic

/-! Time sums of the drift, the two innovations, the large terms and
their corresponding count costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream Finset
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {n : ℕ} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (a : E → ℝ) (b : ℝ)

def rateAt (j : Fin (2*n)) (ω : World N V E (2*n)) :=
  Flow.rate G a ω.1 (Ito.time b n j.val) (Mesh.X ω.2 j.val)

def drift (ω : World N V E (2*n)) :=
  ∑ j ∈ Ito.later n, rateAt G a b j ω

def dot (rev : Bool) (j : Fin (2*n)) (ω : World N V E (2*n)) :=
  let k := node rev j
  ∑ d, field G a rev (Ito.time b n k) (now ω k) d * Mesh.innovation rev j ω.2 d

def noise (rev : Bool) (ω : World N V E (2*n)) :=
  ∑ j ∈ Ito.later n, dot G a b rev j ω

def tail (rev : Bool) (ω : World N V E (2*n)) :=
  ∑ j ∈ Ito.later n, ∑ i, largeTerm G a b rev j i ω

def bill (rev : Bool) (ω : World N V E (2*n)) :=
  ∑ j ∈ Ito.later n, charge G a b (node rev j) ω

def orientation (rev : Bool) : ℝ := if rev then -1 else 1

def moderate (rev : Bool) (ω : World N V E (2*n)) :=
  orientation rev * (noise G a b rev ω - tail G a b rev ω)

theorem bill_false (ω : World N V E (2*n)) : bill G a b false ω = total G a b ω := rfl

theorem bill_true (ω : World N V E (2*n)) :
    bill G a b true ω = total G a b ω + (charge G a b (2*n) ω - charge G a b n ω) := by
  have ht := Ito.telescope (fun k => charge G a b k ω) n
  rw [sum_sub_distrib] at ht
  exact (sub_eq_iff_eq_add'.mp ht)

theorem error_eq {K R : ℝ} (w : Difference.Window b K R) (hn : 0 < n)
    {ω : World N V E (2*n)} (h : ω ∈ box N V E (2*n) K R) :
    Flow.error G a ω.1 b n ω.2 =
      G.gain a b (now ω (2*n)) - G.gain a (b/2) (now ω n) -
        Ito.size b n * drift G a b ω - noise G a b false ω + noise G a b true ω :=
  Flow.error_eq G a ω.1 w.hb w.hK8 hn h.1 ω.2 (fun i => (h.2 i).trans w.hR8)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
