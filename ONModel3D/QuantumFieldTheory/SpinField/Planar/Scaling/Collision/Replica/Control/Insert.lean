module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Definition

/-! After one or two external legs have been assigned to the current
ring, the other vertical field can leave up to two extra open legs.
Only opposite charges on this field can introduce another short edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge
open Truncate (Table)

variable {I E : Type} [Fintype I] [DecidableEq I]

structure Units.Opposite (R : Units I) (v : I → ℝ) (p n s t : I → ℕ)
    (F : Table I) (c : ℝ) : Prop where
  plain : ∀ p' n', p' ≤ p → n' ≤ n → F p' n' s t ≤ c * R.value p' n' s t
  minus : ∀ p' n' h, p' ≤ p → n' ≤ n → v h ≠ 0 →
    F p' n' (s + Pi.single h 1) t ≤ c * R.value p' n' s t * R.b h
  plus : ∀ p' n' k, p' ≤ p → n' ≤ n → v k ≠ 0 →
    F p' n' s (t + Pi.single k 1) ≤ c * R.value p' n' s t * R.a k
  pair : ∀ p' n' h k, p' ≤ p → n' ≤ n → v h ≠ 0 → v k ≠ 0 →
    F p' n' (s + Pi.single h 1) (t + Pi.single k 1) ≤
      c * R.value p' n' s t * R.b h * R.a k * R.H k h

structure Units.Repeated (R : Units I) (v : I → ℝ) (p n s t : I → ℕ)
    (F : Table I) (c : ℝ) : Prop where
  plain : ∀ n', n' ≤ n → F p n' s t ≤ c * R.value p n' s t
  plus : ∀ n' k, n' ≤ n → v k ≠ 0 →
    F p n' s (t + Pi.single k 1) ≤ c * R.value p n' s t * R.a k
  pair : ∀ n' h k, n' ≤ n → v h ≠ 0 → v k ≠ 0 →
    F p n' s (t + Pi.single h 1 + Pi.single k 1) ≤ c * R.value p n' s t * R.a h * R.a k

variable [Fintype E] (g : Graph I E) (v w : I → ℝ)

def budget (d : ℕ) := mass g (v+w) * ((d+2).factorial : ℝ)

def Truncate.oppositeTerm (i j : I) : Table I :=
  fun p n s t => counted g (v+w) p n (s + Pi.single j 1) (t + Pi.single i 1)

def Truncate.repeatedTerm (i j : I) : Table I :=
  fun p n s t => counted g (v+w) p n (s + Pi.single i 1 + Pi.single j 1) t

def Truncate.flippedTerm (hv : 0 ≤ v) (hw : 0 ≤ w) (i j : I) : Table I :=
  fun p n s t => Star.reading g v w hv hw p n s t (Pi.single j 1) (Pi.single i 1)

def Truncate.markedTerm (hv : 0 ≤ v) (hw : 0 ≤ w) (j : I) : Table I :=
  fun p n s t => Star.reading g v w hv hw p n s t 0 (Pi.single j 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
end
