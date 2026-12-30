module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Deep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Phase.Mask

/-! A complete cell record for a single transition. Each step
reveals one more class of the record. The starting letter and
all earlier disclosures are retained even for corrected channels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical

abbrev Cell (R : ℕ) := ↥(box (8*R))
abbrev Task (s R : ℕ) := Fin s × Cell R

structure Tape (Ω Θ U V C E : Type) (s m R : ℕ) where
  cell : Cell R → Ω → C
  extra : Ω → E
  letter : C → V
  input : C → Word U m
  grade : Fin s → C → Set C
  phase : Θ → Fin s → Site
  logK : C → ℝ

variable {Ω Θ U V C E : Type} {s m R R' p l L L' : ℕ}

namespace Tape

variable (W : Tape Ω Θ U V C E s m R)

def top (x : Ω) : Word V (8*R) := fun i => W.letter (W.cell i x)

def value (e : Task s R) (x : Ω) := W.grade e.1 (W.cell e.2 x)

def prior (p : ℕ) (t : Θ) (e : Task s R) (k : Cell R) : Prop :=
  Phase.address p (W.phase t e.1 + k.val) < Phase.address p (W.phase t e.1 + e.2.val)

def known (p : ℕ) (t : Θ) (e : Task s R) (k : Cell R) (x z : Ω) : Prop :=
  W.top x k = W.top z k ∧
  (∀ j : Fin s, j < e.1 → W.value (j,k) x = W.value (j,k) z) ∧
  (W.prior p t e k → W.value (e.1,k) x = W.value (e.1,k) z)

def key (p l : ℕ) (t : Θ) (e : Task s R) (x : Ω) : Set Ω :=
  {z | ∀ k : Cell R, k.val ∈ Trace.window l e.2.val → W.known p t e k z x}

def ports (p : ℕ) (t : Θ) (e : Task s R) : Ports Ω where
  all i x z := (∀ h : i ∈ box (8*R), W.cell ⟨i,h⟩ x = W.cell ⟨i,h⟩ z) ∧
    (i ∉ box (8*R) → W.extra x = W.extra z)
  visible i x z := ∀ h : i ∈ box (8*R), W.known p t e ⟨i,h⟩ x z
  kept i x z := ∀ h : i ∈ box (8*R), W.known p t e ⟨i,h⟩ x z

/-- The image consists of complete records. An entire cell can be
changed at once, even when its individual grades have constraints. -/
structure Complete : Prop where
  recover : ∀ c d, W.letter c = W.letter d → (∀ j, W.grade j c = W.grade j d) → c = d
  unique : ∀ x z, W.extra x = W.extra z → (∀ i, W.cell i x = W.cell i z) → x = z
  patch : ∀ (x z : Ω) (i : Cell R), ∃ y : Ω, W.extra y = W.extra x ∧
    W.cell i y = W.cell i z ∧ ∀ k, k ≠ i → W.cell k y = W.cell k x

variable [Fintype Ω] [Fintype Θ] (J : Joint Ω Θ U V R' R)

def rate (p l : ℕ) (t : Θ) (e : Task s R) (x : Ω) :=
  Trace.conditional univ J.Q.mass (W.key p l t e) (W.value e)
    (W.key p l t e x) (W.value e x)

def fee (p l : ℕ) (t : Θ) (i : Cell R) (x : Ω) :=
  W.logK (W.cell i x) - ∑ j : Fin s, Real.log (W.rate J p l t (j,i) x)

def point (m : ℕ) (i z : Site) := (width m) • i + z

def block [Nonempty U] (m : ℕ) (F : ∀ k, Word U k → ℝ) (L' : ℕ) (i : Site) (x : Ω) :=
  ∑ z ∈ box m, Reflect.partialField F (3*L')
    (Reference.shift (point m i z) (Carrier.extend (J.X x)))

end Tape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
