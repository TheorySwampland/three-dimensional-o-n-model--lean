module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Minor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Near.Minor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use a single estimate for a radial weight and a controlled nonradial perturbation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian Critical
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub mass_pos)
open Frame.Shell (δ)

namespace Transport

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p : Hole} {U R L A Q s : ℝ} {X : Observable}


open MeasureTheory Stress.Fixed.Construction.Mesh
open Rigid.Special.WallFilter (Scalar Polar)
variable {Z : Site → ℝ} {s₀ : ℝ} {i : Fin 3}


open Asymmetric (vacuum)

def rate {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) (L d R H : ℝ) :=
  max (2*Count.volumeCost * bill S L d R H)
    (spend S.P L (power S) d R H * (g.polarCost*S.Z))


theorem bill_nonneg {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) (hL : 1 ≤ L)
    (hd : 0 ≤ d) (hR : 0 ≤ R) (hH : 0 ≤ H) : 0 ≤ bill S L d R H := by
  have hs := spend_nonneg (P := S.P) hL hd hR hH (by linarith only [S.small.2] :
    1+3*S.η < 9/4)
  have h₀ := S.P.field.positive
  have h₁ := S.E.price
  have h₂ := S.E.base
  have h₃ : 0 < S.W := by linarith only [S.wide.2]
  unfold bill volume
  positivity

namespace Wall

variable (h : Wall F S r R)
include h

theorem ring (hz : F.Radial r Z) (i : Fin 3)
    (ha : Local F S.P f l R d L) (hl : l ≤ S.W*r)
    (hH : 0 ≤ H) (ht : Last F f R H) (hq : 0 ≤ Q)
    {Y J : Site → ℝ} (hj : ∀ z, ‖F.position z‖ ∈ Icc r (2*r) →
      |Y z - F.mean f (F.mask (S.W*r) 0 f (F.interaction z))| ≤ Q)
    (hJ : J = 1 ∨ ∀ z, ‖F.position z‖ ∈ Icc r (2*r) → |J z| ≤ r/R) :
    |∑ z ∈ Count.annulus (Count.inner (exp F.t) r),
      F.ringMoment Z i z * (J z * (Y z - vacuum F z))| ≤
      2*Count.volumeCost*r^4*Q + rate S L d R H * (r^4 * terminal F S r R) := by

  have hr := h.positive
  have hv := h.terminal_nonneg
  have hR := h.last_pos
  have hm : 0 ≤ r^4 * terminal F S r R := by positivity
  rcases hJ with rfl|hJ
  · simp only [Pi.one_apply,one_mul]
    refine (h.radial hz i ha hl hH ht hq hj).trans (add_le_add le_rfl ?_)
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (le_max_right _ (spend S.P L (power S) d R H * (g.polarCost*S.Z))) hm)
  have hp := bill_nonneg S ha.cost ha.size.1.le hR.le hH
  have hb : 0 ≤ Q + bill S L d R H * terminal F S r R := by positivity
  have hx (z) (hs : ‖F.position z‖ ∈ Icc r (2*r)) :
      |J z * (Y z - vacuum F z)| ≤ Q + bill S L d R H * terminal F S r R := by
    rw [abs_mul]
    have hj₀ := hJ z hs
    have hj₁ := hj₀.trans ((div_le_one hR).mpr (h.grow.trans h.order))
    refine (mul_le_mul_of_nonneg_left (abs_sub_le (Y z) (F.mean f (F.mask (S.W*r) 0 f (F.interaction z))) (vacuum F z)) (abs_nonneg (J z))).trans ?_
    rw [mul_add]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hj₁).trans (hj z hs))
      ((mul_le_mul_of_nonneg_right hj₀ (abs_nonneg _)).trans (h.minor hs ha hl hH ht))
  refine (Near.absolute hz hr h.room hb hx i).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (le_max_left (2*Count.volumeCost * bill S L d R H) _) hm)

end Wall
end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
