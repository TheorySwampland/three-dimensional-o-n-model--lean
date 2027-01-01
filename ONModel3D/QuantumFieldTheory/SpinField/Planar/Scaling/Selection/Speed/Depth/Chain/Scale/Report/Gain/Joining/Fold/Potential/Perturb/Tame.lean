module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Marked

/-! Bound the marked remainder and the two input curves with the same orders and temporal rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Finset Reference
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Pair Form extract extract_sum recover update update_form)
open Actual.Jet (curve)
open scoped Classical

open Filter MeasureTheory NonGaussian
open Actual.Jet (Tame Panel)
open Actual.Update.Ring (Step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Polynomial (multiply nonlinear)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {l : Filter ℕ} {R S : ℕ → ℕ}
    {p q : ℕ → ℕ → Letters A} {U V : ℕ → Panel A X S}
    {m N : ℕ} {K : Channel (width m) A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {η : ℝ} {hc : Meet.Mixing.Interior K}

omit [Nonempty A] in
theorem curve_tame (h : ∀ n < N, Tame l R p q (U n)) :
    Tame l R p q (fun s (x : X × ℝ) j => curve (fun n => U n s x.1 j) N x.2) :=
  Tame.sum (J := univ) (U := fun (i : Fin N) s (x : X × ℝ) j =>
    x.2^(i.val+1) • U i.val s x.1 j) (fun i _ => multiply (h i i.isLt) _)

theorem tail_tame (hr : Update.Ring.Physical ν η) (he : Screen ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (p s i) (q s i) η)
    (hp : ∀ s i L x, 0 < entries (p s i) L x) (hq : ∀ s i L x, 0 < entries (q s i) L x)
    (hu : ∀ n < N, Tame l R p q (U n)) (hv : ∀ n < N, Tame l R p q (V n)) (D : ℕ) :
    Tame l R q p (fun s (x : X × ℝ) i => tail (fun n => U n s x.1 i)
      (fun n => V n s x.1 i) (marked hc (hp s i) (hq s i) (S s)) D N x.2) := by
  let M := (D+1)*N
  let Q (s i : ℕ) := marked hc (hp s i) (hq s i) (S s)
  let P (d : ℕ) (t : ℝ) : Panel A X S := fun s x i => Q s i d
    (joint (fun n => U n s x i) (fun n => V n s x i) N t)
  have ht' (d : ℕ) (t : ℝ) : Tame l R q p (P d t) :=
    Potential.tame (Tame.curve hu t) (Tame.curve hv t) hr he ht hp hq (Nat.succ_pos d)
  let E (k : ℕ) : Panel A X S := fun s x i =>
    part (fun n => U n s x i) (fun n => V n s x i) (Q s i) D N M k
  have he' (k : ℕ) : Tame l R q p (E k) :=
    Tame.sum (J := range D) (U := fun d s x i => extract M k (fun t => P d t s x i))
      (fun d _ => Tame.coefficient (ht' d) _ _)
  exact Tame.sum (J := range (M+1) \ range (N+1))
    (U := fun k s (x : X × ℝ) i => x.2^(k-(N+1)) • E k s x.1 i)
    (fun k _ => multiply (he' k) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
