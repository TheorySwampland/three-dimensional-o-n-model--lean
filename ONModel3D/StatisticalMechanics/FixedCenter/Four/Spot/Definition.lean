module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Region
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity.Definition

/-! Either an original site or an auxiliary center. Each carries two complex amplitudes and a bounded set of incident branches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

abbrev Site (V E : Type) := V ⊕ E

def atSide (p : Bool) (i : Side E) : Site V E :=
  if p then .inl (corner G.u G.v i) else .inr i.1

def value (j : Site V E) (q : Base N V E) (p : Bool) : ℂ :=
  Sum.elim (fun v => G.A q.1 v p) (fun e => q.2 (e,p)) j

def scale (C : ℝ) (j : Site V E) := Sum.elim (fun _ => (1:ℝ)) (fun _ => C) j

def level (C : ℝ) (j : Site V E) (q : Base N V E) := ‖value G j q true‖ / scale C j

def size (C : ℝ) := 1 / (1024 * C)

def patch [DecidableEq V] [DecidableEq E] (I : Finset E) (j : Site V E) : Prop :=
  Sum.elim (fun v => v ∈ Fill.X G I) (fun e => e ∈ I) j

def localEdge [DecidableEq V] [DecidableEq E] [Fintype E] (j : Site V E) : Finset E :=
  univ.filter fun e => Sum.inl (G.u e) = j ∨ Sum.inl (G.v e) = j ∨ Sum.inr e = j

def ends [DecidableEq V] [DecidableEq E] [Fintype E] (j : Site V E) : Finset (Side E) :=
  univ.filter fun i => atSide G true i = j ∨ atSide G false i = j

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
