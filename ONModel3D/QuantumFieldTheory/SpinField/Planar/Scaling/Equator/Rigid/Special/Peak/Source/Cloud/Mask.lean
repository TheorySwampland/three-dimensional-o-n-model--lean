module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A masked scalar or spin is a reading in the full source. One
or two disjoint masks reproduce exactly the punctures used in the
analytic expansion, with the original denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology
open Mixed (Symbol Table slot)
open Stress.Fixed Stress.Fixed.Construction
open Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame CompactSource cut cut_zero)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {f : Point 2 → ℝ} {r s : ℝ} {p q : Site}

def shield (F : Frame) (X : Observable) (k : Symbol) (p : Site)
    (r : ℝ) (f : Point 2 → ℝ) :=
  F.mask r p f (shift p (slot F.ν F.t X k))

theorem puncture_one (F : Frame) (p : Site) (r : ℝ) (f : Point 2 → ℝ) :
    puncture (F.position ∘ ![p]) ![r] f = f - F.removed r p f := by
  funext x
  simp [puncture, Frame.removed, mul_sub]

theorem puncture_two (hr : 0 < r) (hs : 0 < s)
    (hpq : 4*r + 4*s ≤ dist (F.position p) (F.position q)) (f : Point 2 → ℝ) :
    puncture (F.position ∘ ![p,q]) ![r,s] f = f - F.removed r p f - F.removed s q f := by
  funext x
  simp only [puncture, Fin.prod_univ_two, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.sub_apply, Frame.removed]
  have hh := hpq.trans (dist_triangle _ x _)
  rw [dist_comm (F.position p), dist_eq_norm x (F.position p),
    dist_eq_norm x (F.position q)] at hh
  rcases le_or_gt (4*r) ‖x-F.position p‖ with h|h
  · rw [cut_zero hr h]
    ring
  rw [cut_zero hs (by linarith only [h, hh])]
  ring

theorem shield_one (hρ : 0 < F.ρ) (hf : CompactSource f)
    (X : Observable) (k : Symbol) (p : Site) (r : ℝ) :
    F.mean f (shield F X k p r f) =
      F.read f (puncture (F.position ∘ ![p]) ![r] f) (post F X ![k] ![p]) := by
  have he : post F X ![k] ![p] = shift p (slot F.ν F.t X k) := by
    funext σ
    simp [post, Transfer.group, shift]
  rw [he, puncture_one, Frame.read_replace hρ
    (hf.sub (hf.removed F r p)).integrable hf.integrable, sub_right_comm, sub_self, zero_sub]
  rfl

theorem shield_two (hρ : 0 < F.ρ) (hf : CompactSource f)
    (X : Observable) (k l : Symbol) (hr : 0 < r) (hs : 0 < s)
    (hpq : 4*r + 4*s ≤ dist (F.position p) (F.position q)) :
    F.mean f (shield F X k p r f * shield F X l q s f) =
      F.read f (puncture (F.position ∘ ![p,q]) ![r,s] f) (post F X ![k,l] ![p,q]) := by
  have he : post F X ![k,l] ![p,q] = shift p (slot F.ν F.t X k) *
      shift q (slot F.ν F.t X l) := by
    funext σ
    simp [post, Transfer.group, shift, Fin.prod_univ_two]
  have hp := hf.sub (hf.removed F r p)
  have hq := hp.sub (hf.removed F s q)
  rw [he, puncture_two hr hs hpq, Frame.read_replace hρ hq.integrable hp.integrable,
    Frame.read_replace hρ hp.integrable hf.integrable]
  have hsub (g k : Point 2 → ℝ) : g-k-g = -k := by abel
  rw [hsub, hsub]
  unfold shield Frame.mask
  change F.read f f _ = F.read f f _
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
