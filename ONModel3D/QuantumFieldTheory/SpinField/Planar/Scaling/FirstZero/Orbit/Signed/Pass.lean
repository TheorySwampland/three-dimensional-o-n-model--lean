module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Positive
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Flow.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Pass

/-! The cap is applied to each stack of the common ensemble. Its
weighted error and the two-end transfer error are controlled before
drawing the remote block, for both choices of the dose sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed

open Collision Filter
open Return (Tail)
open Cloud (Stage)
open Collision.Ring (Stack)
open Collision.Evolution (Fits Budget Band Ensemble)
open Replica.Free (Legs)
open Projection (Proper block left right band Close actual main X Y scale unit unit_pos
  coefficient_pos scaleReading combined_fold field fold_const_mul fold_bound)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {S : Stack} {A : Band}
    {X₀ : LatticeFamily} {μ : FieldLaw 2} {q : Cycle} {k : ℕ} {s R δ ε T : ℝ}
    {D : Ensemble} {W : Peak.Windows}

private theorem clipped {U : Tail} (h : Sample ν X₀ z μ Δ U)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (hs : Proper k s)
    (hD : Evolution.Average D) (hf : ∀ S ∈ D.support, Fits Q A S)
    (p : Bool) (d : ℕ) (hε : 0 < ε) :
    ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs}, Coupled.Clear A a.2 P N →
      P.length+N.length ≤ d →
      |Cloud.sum D (fun S => block ν z (Coupled.useStack p S) k a P N) -
        Projection.coefficient k * Coupled.both p D ν z k left (right s) a P N| ≤ ε := by
  filter_upwards [(eventually_all_finset D.support).mpr fun S hS =>
    clip (Coupled.use_fits (hf S hS) p) h hd hs d hε] with a ha P N hc hl
  rw [Coupled.both,← Cloud.sum_const_mul]
  exact hD.bound fun S hS => ha S hS hc hl

theorem pass (h : Selected ν X₀ z μ Δ q)
    (hd : Terminal.Degree (unitReading μ) (k+2)) (hs : Proper k s)
    (hr : 10 ≤ R) (ht : 0 ≤ T) (hδ : 0 < δ)
    (hf : Fits Q (band W R hδ) S)
    (hT : Q.M * |T| + Q.M * |T| + S.total Q.M ≤ Q.T) (hε : 0 < ε) :
    ∃ D : Ensemble, Evolution.Average D ∧ (∀ S ∈ D.support, Fits Q (band W R hδ) S) ∧
      ∀ p, ∀ᶠ a in (stage q.main : Filter Stage),
        Close W a.2 δ ε (actual p D ν z Δ k R s T a)
          (main ν z Δ (Coupled.useStack p S) k R (X s T) (Y s T p) a) := by
  have hx := Flow.origin_rates h
  have hy := Flow.tip_rates h hd
  have he := Layers.slope_highest h hd (by omega)
  rw [← hs.2.2] at he
  rw [he] at hx hy
  have hsc := hs.scale_pos T
  have hun := unit_pos Δ (by linarith only [hr] : 0 < R) k
  have hco := coefficient_pos k
  let d := 6+2*(k+2)
  obtain ⟨D,hD⟩ := Paired.joint hf h hx hy d left (right s) T hT
    (by positivity : 0 < ε * unit Δ R k / (2 * scale s T * Projection.coefficient k))
  refine ⟨D,hD.prob,hD.fit,fun p => ?_⟩
  have ht' : Coupled.time p T = T := by cases p <;> simp [Coupled.time,abs_of_nonneg ht]
  have hclip := clipped h.toSample hd hs hD.prob hD.fit p d
    (by positivity : 0 < ε * unit Δ R k / (2 * scale s T))
  filter_upwards [probe_clear q.main W hr hδ,hclip,hD.bound p] with a hclear hc hj P N hsites hlen
  rw [actual,main,scaleReading,scaleReading,combined_fold,field,← fold_const_mul,← fold_const_mul]
  refine fold_bound (Cloud.cube_prob ..) fun L hL hsup => ?_
  have hcl := hclear hsites L hsup
  have hl : P.length+(N++L).length ≤ d := by rw [List.length_append,hL]; dsimp [d]; omega
  have hpair := hj hcl hl
  rw [ht'] at hpair
  rw [Coupled.pair,X,Y,Coupled.product_hom]
  exact Projection.rescale hsc hco hun (hc hcl hl) hpair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Signed
