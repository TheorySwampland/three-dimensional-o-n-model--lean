module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Sparse.Last
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The final transfer is linear in the weak volume and the far core estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Packing Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub)
open Frame.Shell (δ)

namespace Sparse

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p p' : Hole}


variable {U D p R E t n ε A : ℝ} {W : Source.Lattice.Window}

variable {L T₀ : ℝ}
variable (s : Fee.Stage F S W M a q p D l b U ε)
    (h : Plan S b U ε t K)

open Asymmetric (vacuum)
open Transport (Last Wall terminal power)
variable {i : Fin 3} {c : Point 2} {J : Site → ℝ}


variable {ν : Construction.Mesh.Grid.Law} {j β : ℝ}

open Transport (bill spend)

def blend (S : Shell ν B g) (L : ℝ) := Transport.rate S L 1 1 1

theorem volume_rate (S : Shell ν B g) (hL : 1 ≤ L) :
    0 ≤ Transport.volume S L := by
  have he := S.P.field.positive
  have hu : 0 < S.W := by linarith only [S.wide.2]
  unfold Transport.volume
  positivity

theorem spend_le {P : Pricing ν B} (hL : 1 ≤ L) (hp : p < 9/4)
    (hd : d*R^3 ≤ A) (hH : H ≤ A) :
    spend P L p d R H ≤ spend P L p 1 1 1 * A := by
  have hc := P.field.positive
  have ht := transferCost_pos P.wall.pos
    (show 0 < (P.C+L)*8^(3/4:ℝ) by positivity) hp
  simp only [spend,one_pow,mul_one]
  rw [add_mul _ 1 A,one_mul]
  exact add_le_add ((mul_assoc _ d _).trans_le (mul_le_mul_of_nonneg_left hd ht.le)) hH

theorem rate_le (S : Shell ν B g) (hL : 1 ≤ L) (hd : d*R^3 ≤ A)
    (hd' : 0 ≤ d) (hR : 0 ≤ R) (hH : H ≤ A) (hh : 0 ≤ H) :
    |Transport.rate S L d R H| ≤ |blend S L| * A := by
  have hi : 0 ≤ A := hh.trans hH
  have hp : 1+3*S.η < 9/4 := by linarith only [S.small.2]
  have hu := S.E.price
  have hv := S.E.base
  have hc := Count.volumeCost_pos
  have hz := S.layer_pos
  have hg := g.polarCost_pos

  have h₀ := volume_rate S hL
  have hb : bill S L d R H ≤ bill S L 1 1 1 * A := by
    have hs := spend_le (P := S.P) hL hp hd hH
    have he := add_le_add (mul_le_mul_of_nonneg_left hs hu.le)
      (mul_le_mul_of_nonneg_left hd (mul_nonneg hv.le h₀))
    simp only [bill,one_pow,mul_one]
    rw [add_mul _ _ A,mul_assoc S.E.C,mul_assoc (S.E.D * Transport.volume S L)]
    exact he
  have h₁ : 0 ≤ Transport.rate S L d R H :=
    (mul_nonneg (mul_nonneg zero_le_two hc.le)
      (Transport.bill_nonneg S hL hd' hR hh)).trans (le_max_left ..)
  rw [abs_of_nonneg h₁]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) hi)
  unfold blend Transport.rate
  rw [max_mul_of_nonneg _ _ hi]
  refine max_le_max ?_ ?_
  · rw [mul_assoc (2*Count.volumeCost) _ A]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  · rw [mul_right_comm _ _ A]
    exact mul_le_mul_of_nonneg_right
      (spend_le (P := S.P) hL (Transport.power_mem S).2 hd hH) (by positivity)

end Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
