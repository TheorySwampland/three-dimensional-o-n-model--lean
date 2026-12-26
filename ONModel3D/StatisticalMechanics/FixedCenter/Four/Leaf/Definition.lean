module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand.Result

/-! The finite angular graph observed at a single time in
centerstep/stream.md (2). There is one leaf for every endpoint of a
bond and one central vertex for the bond. Each two-edge strand is
oriented from the original site through the leaf to the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

abbrev Side (E : Type) := E × Bool
abbrev Vertex (V E : Type) := V ⊕ E ⊕ Side E
abbrev Bond (E : Type) := Side E × Bool

def k (i : Side E) : Bond E := (i,true)
def c (i : Side E) : Bond E := (i,false)

def corner (u v : E → V) (i : Side E) := if i.2 then u i.1 else v i.1

def src (u v : E → V) (a : Bond E) : Vertex V E :=
  if a.2 then .inl (corner u v a.1) else .inr (.inr a.1)

def dst (V : Type) (a : Bond E) : Vertex V E :=
  if a.2 then .inr (.inr a.1) else .inr (.inl a.1.1)

def strength (α : Side E → ℝ) (s : ℝ) (T : Side E → ℝ) (a : Bond E) : ℝ :=
  if a.2 then α a.1 * T a.1 else T a.1 / s

/-- Put the entire original shift at the terminal edge of the first leaf. -/
def bias (t : E → ℝ) (a : Bond E) : ℝ :=
  if a.2 && a.1.2 then t a.1.1 else 0

def Pos (T : Side E → ℝ) := ∀ i, 0 < T i

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {u v : E → V} {α T : Side E → ℝ} {t : E → ℝ} {s : ℝ} {i : Side E}

/-- Logarithm of the tilted angular partition. -/
def logZ (u v : E → V) (α : Side E → ℝ) (t : E → ℝ) (s : ℝ) (T : Side E → ℝ) : ℝ :=
  F (src u v) (dst V) (strength α s T) (bias t) 1

/-- Angular pressure increment over the zero-shift graph. -/
def gain (u v : E → V) (α : Side E → ℝ) (t : E → ℝ) (s : ℝ) (T : Side E → ℝ) : ℝ :=
  tableGain (src u v) (dst V) (strength α s T) (bias t) 1

def K (u v : E → V) (α : Side E → ℝ) (t : E → ℝ) (s : ℝ) (T : Side E → ℝ) (i : Side E) :=
  Arrow.mean (src u v) (dst V) (strength α s T) (bias t) (k i)

def C (u v : E → V) (α : Side E → ℝ) (t : E → ℝ) (s : ℝ) (T : Side E → ℝ) (i : Side E) :=
  Arrow.mean (src u v) (dst V) (strength α s T) (bias t) (c i)

def terminal (u v : E → V) (α : Side E → ℝ) (t : E → ℝ)
    (s : ℝ) (T : Side E → ℝ) (i : Side E) :=
  K u v α t s T i - K u v α 0 s T i

def central (u v : E → V) (α : Side E → ℝ) (t : E → ℝ)
    (s : ℝ) (T : Side E → ℝ) (i : Side E) :=
  C u v α t s T i - C u v α 0 s T i

def w (u v : E → V) (α : Side E → ℝ) (t : E → ℝ) (s : ℝ) (T : Side E → ℝ) (i : Side E) :=
  terminal u v α t s T i / T i

def z (u v : E → V) (α : Side E → ℝ) (t : E → ℝ) (s : ℝ) (T : Side E → ℝ) (i : Side E) :=
  central u v α t s T i / T i

def drift (u v : E → V) (α : Side E → ℝ) (t : E → ℝ)
    (s : ℝ) (T : Side E → ℝ) (i : Side E) :=
  (1/2 + K u v α t s T i) / T i

def logRadial (a s r : ℝ) := Real.log (r / s) - (r^2 + 1) / (2*s) - s*a^2/2

def density (u v : E → V) (α : Side E → ℝ) (t : E → ℝ) (s : ℝ) (T : Side E → ℝ) :=
  Real.exp ((∑ i, logRadial (α i) s (T i)) + logZ u v α t s T)

def partialD (f : (Side E → ℝ) → ℝ) (T : Side E → ℝ) (i : Side E) :=
  deriv (fun r => f (Function.update T i r)) (T i)

def secondD (f : (Side E → ℝ) → ℝ) (T : Side E → ℝ) (i : Side E) :=
  partialD (fun R => partialD f R i) T i

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
