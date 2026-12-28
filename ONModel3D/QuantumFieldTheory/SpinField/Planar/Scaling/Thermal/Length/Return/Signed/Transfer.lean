module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired.Absolute
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Pass

/-! The cap is applied to each stack of the common ensemble. Its
weighted error and the two-end transfer error are controlled before
drawing the remote block, for both choices of the dose sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed

open Collision Filter
open FirstZero.Orbit (stage unitReading)
open FirstZero.Return (Tail)
open Cloud (Stage)
open Collision.Ring (Stack)
open Collision.Evolution (Ensemble)
open Replica.Free (Legs)
open Projection (Proper block left right band Close actualAt mainAt
  unitAt unit_pos_at
  coefficient_pos scaleReading combined_fold field fold_const_mul fold_bound)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ} {S : Stack} {A : Evolution.Band}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {k : ℕ} {s R δ ε T : ℝ}
    {D : Ensemble} {W : Peak.Windows}

theorem clipped_at {U : Tail} (h : SampleAt ν X₀ z μ Γ U)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (hs : Proper k s)
    (hD : Evolution.Average D) (hf : ∀ S ∈ D.support, FitsAt Q A S)
    (p : Bool) (d : ℕ) (hε : 0 < ε) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs}, Coupled.Clear A a.2 P N →
      P.length+N.length ≤ d →
      |Cloud.sum D (fun S => block (ν a.2) z (Coupled.useStack p S) k a P N) -
        Projection.coefficient k * Coupled.both p D (ν a.2) z k left (right s) a P N| ≤ ε := by
  filter_upwards [(eventually_all_finset D.support).mpr fun S hS =>
    clip_at ((hf S hS).use_fits_at p) h hd hs d hε] with a ha P N hc hl
  rw [Coupled.both,← Cloud.sum_const_mul]
  exact hD.bound fun S hS => ha S hS hc hl

theorem transfer_at {U : Tail} (h : SampleAt ν X₀ z μ Γ U)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (hs : Proper k s)
    (hr : 10 ≤ R) (ht : 0 ≤ T) (hδ : 0 < δ) (hε : 0 < ε)
    (hD : Paired.JointAt U Q (band W R hδ) S D k (6+2*(k+2)) left (right s)
      (fun p => Terminal.Matrix.flow 2 (2*s^2) (Coupled.time p T) left)
      (fun p => Terminal.Matrix.flow (2*s^2) 2 (Coupled.time p (-T)) (right s))
      (ε * unitAt Γ R k / (2 * Projection.scale s T * Projection.coefficient k))) :
    ∀ p, ∀ᶠ a in (stage U : Filter Stage),
      Close W a.2 δ ε (actualAt p D (ν a.2) z Γ k R s T a)
        (mainAt (ν a.2) z Γ (Coupled.useStack p S) k R (Projection.X s T) (Projection.Y s T p) a) := by
  intro p
  have hsc := hs.scale_pos T
  have hun := unit_pos_at Γ (by linarith only [hr] : 0 < R) k
  have hco := coefficient_pos k
  let d := 6+2*(k+2)
  have ht' : Coupled.time p T = T := by cases p <;> simp [Coupled.time,abs_of_nonneg ht]
  have hclip := clipped_at h hd hs hD.prob hD.fit p d
    (by positivity : 0 < ε * unitAt Γ R k / (2 * Projection.scale s T))
  filter_upwards [probe_clear U W hr hδ,hclip,hD.bound p] with a hclear hc hj P N hsites hlen
  rw [actualAt,mainAt,scaleReading,scaleReading,combined_fold,field,← fold_const_mul,← fold_const_mul]
  refine fold_bound (Cloud.cube_prob ..) fun L hL hsup => ?_
  have hcl := hclear hsites L hsup
  have hl : P.length+(N++L).length ≤ d := by rw [List.length_append,hL]; dsimp [d]; omega
  have hpair := hj hcl hl
  rw [ht'] at hpair
  rw [Coupled.pair,Projection.X,Projection.Y,Coupled.product_hom]
  exact Projection.rescale hsc hco hun (hc hcl hl) hpair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed
