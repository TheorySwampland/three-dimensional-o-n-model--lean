module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Tame

/-! Only finitely many mixed coefficients of the two lower curves contribute at each order, with a common time weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Actual.Update.Power (Pair Bound extract update)
open Actual.Jet (Panel Tame discount_power)
open Actual.Update.Ring (Step)
open Meet.Green (discount discount_pos)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {l : Filter ℕ} {R S : ℕ → ℕ}
    {p q : ℕ → ℕ → Letters A} {U V : Panel A X S}
    {m : ℕ} {K : Channel (width m) A} {ν : ProbabilityMeasure Ω} {η κ : ℝ}
    {hc : Meet.Mixing.Interior K} {n d : ℕ}

open Meet.Reading (positive)
open Actual.Jet (Fields Laws input following curve)
variable
    {Y Z : Fields X q} {F D : Laws A X S}
    (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ)

def forcing (hc : Meet.Mixing.Interior K) (Y : Fields X q) (F : Laws A X S)
    (Z : Fields X q) (D : Laws A X S) (d : ℕ) : Panel A X S :=
  fun s x j => source hc hκ (hq s) (Y s x) (F s x) (Z s x) (D s x) d j

set_option maxHeartbeats 650000 in
theorem forcing_tame (hr : Update.Ring.Physical ν η) (he : Screen ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (hy : ∀ d < n, Tame l R q (following q) (input hκ hq Y F d))
    (hv : ∀ d < n, Tame l R q (following q) (input hκ hq Z D d)) :
    Tame l R (following q) q (forcing hκ hq hc Y F Z D n) := by
  let P (t : ℝ) : Panel A X S := fun s x i =>
    curve (fun d => input hκ hq Y F d s x i) n t
  let V (t : ℝ) : Panel A X S := fun s x i =>
    signal (fun d => input hκ hq Z D d s x i) n t
  have hp (t : ℝ) : Tame l R q (following q) (P t) := Tame.curve hy t
  have hw (t : ℝ) : Tame l R q (following q) (V t) :=
    Tame.sum (J := univ) (U := fun (j : Fin n) s x i => t^j.val • input hκ hq Z D j.val s x i)
      (fun j _ => (hv _ j.isLt).scale _)
  let T (d : ℕ) (t : ℝ) : Panel A X S := fun s x i =>
    direction hc (positive (hq s i) hκ) (positive (hq s (i+1)) hκ)
      (S s) (d+1) (P t s x i,V t s x i)
  have ht' (d : ℕ) (t : ℝ) : Tame l R (following q) q (T d t) :=
    tame (hp t) (hw t) hr he ht (fun s i => positive (hq s i) hκ)
      (fun s i => positive (hq s (i+1)) hκ) (Nat.succ_pos d)
  exact Tame.sum (J := range n)
    (U := fun d s x i => extract ((n+1)^2) n (fun t => T d t s x i))
    (fun d _ => Tame.coefficient (ht' d) _ _)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
