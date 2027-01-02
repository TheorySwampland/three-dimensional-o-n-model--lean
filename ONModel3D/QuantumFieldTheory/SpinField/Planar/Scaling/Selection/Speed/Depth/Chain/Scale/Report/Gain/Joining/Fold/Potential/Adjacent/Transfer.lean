module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Chain
import Mathlib.Tactic.Abel

/-! Differentiate the ordinary comparison at the adjacent detector and combine it with both marked field estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent

open Finset Filter Reference
open Meet (PositiveScale)
open Meet.Reading (Hilbert)
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts zero_decays)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Residual (Rep)
open Actual.Reverse (Cost)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : I → Letters A} {hh : ∀ i, Homogeneous (q i)} {S : I → ℕ}
    {l : Filter I} {y : I → ℝ}
    {V W : ∀ i, Hilbert (q i)} {G H : ∀ i, Reverse.Row A (S i)}
    {k n d : ℕ}

open Perturb.Pick (Price Accurate)
open Actual.Residual (absorb_nat)

open Module
open Actual.Update.Power (Form extract)
open Perturb.Pick (evaluate extract_sub)

variable {X J : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : I → X} {ξ : X} {g : I → ℝ → X} {m : ℕ}
    {P F : ∀ i, ℕ → X → Hilbert (q i)}

theorem affine (x v : X) : Curve 1 (fun t => x+t • v) := by
  let r (b : Bool) : ℕ := if b then 1 else 0
  let L (b : Bool) := if b then v else x
  have hr (b : Bool) : r b ≤ 1 := by cases b <;> decide
  exact Update.Power.recover hr L (fun t => by simp [r,L,add_comm])

variable [FiniteDimensional ℝ X] [Fintype J] (B : Basis J ℝ X)

def vector (y : ℝ) (g : ℝ → X) (n : ℕ) := (y^8)⁻¹ • extract n 1 g

set_option maxHeartbeats 1200000 in
theorem transfer (hy : PositiveScale l y) (hk : 8+k < m)
    (hP : ∀ᶠ i in l, ∀ j < n, Form (j+1) (P i j))
    (hF : ∀ᶠ i in l, ∀ j < n, Form (j+1) (F i j))
    (hg : ∀ᶠ i in l, Curve n (g i))
    (h : ∀ j ∈ range (n*n+1), Error l y hh m (fun i =>
      evaluate (P i) (y i^8 • (x i + (step (n*n)*j) • ξ)) n (y i) -
      evaluate (F i) (g i (step (n*n)*j)) n (y i))) :
    Error l y hh k (fun i =>
      evaluate (direction (P i) ξ) (y i^8 • x i) n (y i) -
      ∑ b, B.repr (vector (y i) (g i) n) b •
        evaluate (direction (F i) (B b)) (g i 0) n (y i)) := by
  let f (i : I) (t : ℝ) :=
    evaluate (P i) (y i^8 • (x i + t • ξ)) n (y i) - evaluate (F i) (g i t) n (y i)
  have hd : n ≤ n*n := Nat.le_mul_self n
  have hf : ∀ᶠ i in l, Curve (n*n) (f i) := by
    filter_upwards [hP,hF,hg] with i hP hF hg
    exact (((affine (x i) ξ).scale (y i^8)).evaluate hP (by simpa using hd) (y i)).sub
      (hg.evaluate hF le_rfl (y i))
  refine Error.remove (d := 8) ((Error.first hy hf h).congr ?_) hy hk
  filter_upwards [hP,hF,hg,hy.pos] with i hP hF hg hp
  unfold f
  rw [extract_sub,direct hP hd,composite B hg hF le_rfl hp,smul_sub]
  rfl

theorem combine {U : ∀ i, Hilbert (q i)} {T V₀ : J → ∀ i, Hilbert (q i)}
    {c : J → I → ℝ} (hy : PositiveScale l y) (hc : ∀ j, Bounded l (c j))
    (h : Error l y hh n (fun i => U i - ∑ j, c j i • T j i))
    (h₁ : Error l y hh n (fun i => U i - V i))
    (h₂ : ∀ j, Error l y hh n (fun i => T j i - V₀ j i)) :
    Error l y hh n (fun i => V i - ∑ j, c j i • V₀ j i) := by
  have ht := Error.sum (T := univ) (X := fun j i => c j i • (T j i - V₀ j i))
    hy (fun j _ => (h₂ j).scale hy (hc j))
  refine ((h.sub h₁ hy).add ht hy).congr (.of_forall fun i => ?_)
  simp only [smul_sub,sum_sub_distrib]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent
end
