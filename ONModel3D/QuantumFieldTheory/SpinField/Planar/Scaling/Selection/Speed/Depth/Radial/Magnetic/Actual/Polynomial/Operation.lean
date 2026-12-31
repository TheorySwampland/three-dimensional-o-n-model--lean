module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Tail

/-! All coefficients of a finite nonlinear substitution, including
the normalized discarded terms, have tempered prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial

open Finset Reference
open Update.Power (Pair Form extract extract_sum recover update update_form)
open Jet (curve)
open scoped Classical

variable {A : Type} {s d N n M k : ℕ}
    {P : Pair A s → Pair A s} (v : ℕ → Pair A s)

open Jet (Tame Panel)
open Filter NonGaussian MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Update.Ring (Physical Step)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type} [NormedAddCommGroup X] {l : Filter ℕ} {R S : ℕ → ℕ}
    {q z : ℕ → ℕ → Letters A} {U : ℕ → Panel A X S}
    {m : ℕ} {K : Channel (width m) A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {η κ : ℝ} {hc : Meet.Mixing.Interior K}

def nonlinear (hc : Meet.Mixing.Interior K) {p q : Letters A}
    (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x) (s d : ℕ) :=
  update hc hp hq s (d+1)

omit [Nonempty A] in
theorem nonlinear_form (hc : Meet.Mixing.Interior K) {p q : Letters A}
    (hp : ∀ L x, 0 < entries p L x) (hq : ∀ L x, 0 < entries q L x) (s d : ℕ) :
    Form (d+2) (nonlinear hc hp hq s d) := update_form hc hp hq s (d+1)

theorem tail_tame (hr : Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (z s i) η)
    (hp : ∀ s i L x, 0 < entries (q s i) L x) (hq : ∀ s i L x, 0 < entries (z s i) L x)
    (h : ∀ i < N, Tame l R q z (U i)) (D : ℕ) :
    Tame l R z q (fun s (x : X × ℝ) i => tail (fun n => U n s x.1 i)
      (nonlinear hc (hp s i) (hq s i) (S s)) D N x.2) := by
  let M := (D+1)*N
  let V (s i : ℕ) := nonlinear hc (hp s i) (hq s i) (S s)
  let P (t : ℝ) : Panel A X S := fun s x i => curve (fun n => U n s x i) N t
  let T (d : ℕ) (t : ℝ) : Panel A X S := fun s x i => V s i d (P t s x i)
  let Q (k : ℕ) : Panel A X S := fun s x i =>
    part (fun n => U n s x i) (V s i) (D := D) N M k
  have hp' (t : ℝ) : Tame l R q z (P t) := Tame.curve h t
  have ht' (d : ℕ) (t : ℝ) : Tame l R z q (T d t) :=
    (hp' t).operation hr ht hp hq (Nat.succ_pos d)
  have hq' (k : ℕ) : Tame l R z q (Q k) :=
    Tame.sum (J := range D) (U := fun d s x i => extract M k (fun t => T d t s x i))
      (fun d _ => Tame.coefficient (ht' d) _ _)
  exact Tame.sum (J := range (M+1) \ range (N+1))
    (U := fun k s (x : X × ℝ) i => x.2^(k-(N+1)) • Q k s x.1 i)
    (fun k _ => multiply (hq' k) _)

variable {p : ℕ → Letters A} (hc : Meet.Mixing.Interior K)
    (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ)

omit [Nonempty A] in
theorem error (Y : Jet.Field p) (F : Jet.Law A s) (i D N : ℕ) (hD : N ≤ D) (t : ℝ) :
    let v := Jet.point hκ hp Y F i
    let T := nonlinear hc (positive (hp i) hκ) (positive (hp (i+1)) hκ) s
    pieces T D (curve v N t) - curve (fun n => Jet.source hc hκ hp Y F n i) N t =
      t^(N+1) • tail v T D N t := by
  intro v T
  exact tail_eq v T (nonlinear_form hc _ _ _) D N hD t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial
end
