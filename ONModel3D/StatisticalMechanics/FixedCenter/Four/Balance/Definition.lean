module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Difference.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Aggregate

/-! A large-count estimate per interval and per direction is the remaining
input for the discrete angular pressure balance. The reverse innovation is
evaluated at the right endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n : ℕ}

def node (rev : Bool) (j : Fin m) := if rev then j.val+1 else j.val

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Graph N V E) (a : E → ℝ)

def field (rev : Bool) (s : ℝ) (z : Snapshot N V E) :=
  if rev then Flow.backward G a z.1 s z.2 else Flow.forward G a z.1 s z.2

def charge (b : ℝ) (k : ℕ) (ω : World N V E (2*n)) :=
  ∑ i, Difference.cost G a b (Ito.time b n k) (now ω k) i

def largeTerm (b : ℝ) (rev : Bool) (j : Fin (2*n)) (i : Side E) (ω : World N V E (2*n)) :=
  let k := node rev j
  let s := Ito.time b n k
  let z := now ω k
  if b⁻¹ < Difference.U G a s z i then
    ∑ l, field G a rev s z (Flow.axis i l) * Mesh.innovation rev j ω.2 (Flow.axis i l)
  else 0

def Large (b A : ℝ) (ν : Measure (World N V E (2*n))) : Prop :=
  ∀ (rev : Bool) (j : Fin (2*n)), j ∈ Ito.later n →
    (∑ i, |∫ ω, largeTerm G a b rev j i ω ∂ν|) ≤
      Ito.size b n * ((∫ ω, charge G a b (node rev j) ω ∂ν) / 262144 + A)

def total (b : ℝ) (ω : World N V E (2*n)) :=
  ∑ j ∈ Ito.later n, charge G a b j.val ω

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
