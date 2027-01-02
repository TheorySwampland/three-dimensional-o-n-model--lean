module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Joint.Linear

/-! Use the physical finite row for each weighted observation, keeping its ordinary and marked outer degrees separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation

open Finset PowerSeries WordJet
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Ancestor.Marginal.Grade (linked agrees basis mono span)
open Actual.Overlap.Interpolation (whole)
open Actual.Update.Power (extract weight_power)
open scoped Classical

variable {N m n d k h : ℕ} {F G : Direction} {f g : ℝ → ℝ}

open Actual.Ancestor
open Selection.Path (origin)
open Selection.Path.Series (origin_comp)
open Lag (replace)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : FormalMultilinearSeries ℝ E E} {x : E} {u v : E → Direction}

open Recovery.Letter (Word)
open Actual.Ancestor
open Actual.Reverse (Row Test lift)
open Posterior (crop)
variable {A : Type} [Fintype A] {s r : ℕ} {hn : r ≤ s}
    {R : Row A s} {P : E → ℕ → Row A s} {U : ℝ → Row A s}
    {G₀ : E → Word A r → Direction} {V : ℝ → Test A r}

def moment (U : Row A s) (hn : r ≤ s) (f : Test A r) := U (lift hn f)

def covariance (U : Row A s) (hn : r ≤ s) (f g : Test A r) :=
  moment U hn (g*f) * moment U hn 1 - moment U hn g * moment U hn f

theorem weighted (hn : r ≤ s) (hT : T 0 = 0)
    (hP : ∀ z, Models k m T x (fun w => Advance.value R (P w) z)
      (fun t => U t (Pi.single z 1)))
    (hG : ∀ y, Models k n T x (fun w => G₀ w y) (fun t => V t y)) :
    Models k (m+n) T x (fun w => Advance.weighted R (P w) (crop hn (G₀ w)))
      (fun t => moment (U t) hn (V t)) := by
  let a := Recovery.Layer.Band.Tree.extract (B := A) hn
  have ht := Models.sum (S := univ)
    (U := fun z w => Advance.value R (P w) z * G₀ w (a z))
    (a := fun z t => U t (Pi.single z 1) * V t (a z)) hT
    (fun z _ => (hP z).mul (hG (a z)) hT)
  exact ht.congr (fun _ => rfl) (fun t => Advance.rowExpansion (U t) (lift hn (V t)))

theorem weighted_real (hn : r ≤ s) (hT : T 0 = 0)
    (hP : ∀ z, Models k m T x (fun w => Advance.value R (P w) z)
      (fun t => U t (Pi.single z 1))) (f : Test A r) :
    Models k m T x (fun w => Advance.weighted R (P w) (crop hn (fun y => C (f y))))
      (fun t => moment (U t) hn f) := by
  exact (weighted (G₀ := fun _ y => C (f y)) (V := fun _ => f) hn hT hP
    (fun y => Models.constant k x hT (f y))).mono le_rfl (by omega)

theorem pair (hn : r ≤ s) (hT : T 0 = 0)
    (hP : ∀ z, Models k m T x (fun w => Advance.value R (P w) z)
      (fun t => U t (Pi.single z 1)))
    (hG : ∀ y, Models k n T x (fun w => G₀ w y) (fun t => V t y)) (f : Test A r) :
    Models k (m+n+m) T x
      (fun w => Insert.pair (fun g => Advance.weighted R (P w) (crop hn g)) f (G₀ w))
      (fun t => covariance (U t) hn f (V t)) := by
  have he := weighted hn hT hP hG
  have ht := weighted (G₀ := fun w y => G₀ w y * C (f y)) (V := fun t => V t*f)
    hn hT hP (fun y => ((hG y).mul (Models.constant k x hT (f y)) hT).mono le_rfl (by omega : n+0 ≤ n))
  have hd := (ht.mul (weighted_real hn hT hP 1) hT).sub
    (he.mul (weighted_real hn hT hP f) hT) hT
  simpa only [Insert.pair,covariance,Pi.one_apply,map_one] using hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation
end
