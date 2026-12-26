module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Single
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Family
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Regularity

/-! First-plane radial velocities and the two angular deviations in
centerstep/drift.md (4), (5), (8), (10). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream
open Leaf (Side)
open scoped ComplexConjugate

variable {N : ℕ+} {V E : Type}

abbrev Space (E : Type) := State (Index E)

def Bounded (K : ℝ) (q : Base N V E) := ∀ l, ‖q.2 l‖ ≤ K

def Small (x : Space E) := ∀ j, |x j| ≤ 1/8

def part (z : ℂ) (l : Fin 2) : ℝ := if l = 0 then z.re else z.im

variable (G : Graph N V E)

def unit (q : Base N V E) (s : ℝ) (x : Space E) (i : Side E) :=
  G.Z q s x (i,true) / (G.T q s x true i : ℂ)

def terminalScore (q : Base N V E) (s : ℝ) (x : Space E) (i : Side E) :=
  (conj (unit G q s x i) * G.drift q (i,true)).re * G.T q s x true i

def centralScore (q : Base N V E) (s : ℝ) (x : Space E) (i : Side E) :=
  G.T q s x true i * (unit G q s x i).re / s

def lift (q : Base N V E) (s : ℝ) (x : Space E) (r : Side E → ℝ) (j : Index E) : ℝ :=
  if j.1.2 then part (unit G q s x j.1.1) j.2 * r j.1.1 else 0

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (t : E → ℝ) (q : Base N V E)

def pressure : Ito.Scalar (Index E) := fun s x => G.gain t s (q,x)

def forward : Ito.Vector (Index E) := fun s x =>
  lift G q s x (Leaf.w G.u G.v (G.amp q true) t s (G.T q s x true))

def backward : Ito.Vector (Index E) := fun s x =>
  lift G q s x (Leaf.z G.u G.v (G.amp q true) t s (G.T q s x true))

def loss (s : ℝ) (x : Space E) (i : Side E) :=
  Leaf.dissipation G.u G.v (G.amp q true) t s (G.T q s x true) i

def deviation (s : ℝ) (x : Space E) (i : Side E) :=
  let α := G.amp q true
  let T := G.T q s x true
  ((terminalScore G q s x i - Leaf.K G.u G.v α 0 s T i) *
    Leaf.terminal G.u G.v α t s T i -
   (centralScore G q s x i - Leaf.C G.u G.v α 0 s T i) *
    Leaf.central G.u G.v α t s T i) / T i ^ 2

def rate (s : ℝ) (x : Space E) := -(∑ i, loss G t q s x i) + ∑ i, deviation G t q s x i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
