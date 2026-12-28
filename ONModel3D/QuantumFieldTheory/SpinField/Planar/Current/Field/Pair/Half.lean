module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Flux
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.SegmentOrient

/-! Unoriented half-edges of the finite graph. The free ends of field
edges have no site, so that walks stop on reaching any of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape

open StatisticalMechanics PhaseDiagram XY.Current XY.Current.Label
open Susceptibility.Average (Rotor)
open NonGaussian.Bridge.Orientation (leg)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} {n : E ⊕ V → ℕ}

abbrev Half (n : E ⊕ V → ℕ) := Copy n × Bool

def other (h : Half n) : Half n := (h.1,!h.2)

theorem other_invol : Function.Involutive (other (n := n)) := fun h => by simp [other]

theorem other_ne (h : Half n) : other h ≠ h := by
  rintro he
  have h' : (!h.2) = h.2 := congrArg Prod.snd he
  cases e : h.2 <;> simp [e] at h'

def orient (a : Bits n) (h : Half n) := if h.2 then a h.1 else !(a h.1)

theorem orient_other (a : Bits n) (h : Half n) :
    orient a (other h) = !(orient a h) := by
  cases h with
  | mk i b => cases b <;> simp [other,orient]

variable (R : Rotor V E)

def endpoint (e : E ⊕ V) (b : Bool) : Option V :=
  Sum.elim (fun t => some (if b then R.u t else R.v t)) (fun x => if b then some x else none) e

def place (h : Half n) := endpoint R h.1.1 h.2

abbrev At (n : E ⊕ V → ℕ) (x : V) := {h : Half n // place R h = some x}

def pointing (a : Bits n) (x : V) (t : At R n x) := orient a t.val

variable [Fintype E] [Fintype V] [DecidableEq V]

omit [Fintype E] [Fintype V] in
private theorem contribution (x : V) (a : Bits n) (i : Copy n) :
    (∑ b : Bool, if place R (i,b) = some x then sign (orient a (i,b)) else 0) =
      edge R x i.1 * sign (a i) := by
  rw [Fintype.sum_bool]
  obtain ⟨e,j⟩ := i
  cases e with
  | inl e =>
    simp [orient,place,endpoint,sign_not,edge,leg]
    split_ifs <;> ring
  | inr y =>
    simp [orient,place,endpoint,edge,leg]

theorem local_flux (x : V) (a : Bits n) :
    (∑ t, sign (pointing R a x t)) = flux R a x := by
  have h := Finset.sum_subtype (F := inferInstanceAs (Fintype (At R n x))) (p := fun t : Half n => place R t = some x)
    (Finset.univ.filter fun t => place R t = some x) (fun t => by simp)
    (fun t => sign (orient a t))
  rw [Finset.sum_filter,Fintype.sum_prod_type] at h
  simp_rw [contribution] at h
  rw [Fintype.sum_sigma] at h
  refine h.symm.trans ?_
  simp only [flux,Finset.mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Tape
end
