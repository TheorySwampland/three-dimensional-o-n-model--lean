module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Endpoint.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Inner
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Use one common distance threshold to pay the short band, the long
band, and the normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Source.Expansion (Family affine Series Line Schedule)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient)

namespace Endpoint

open Source.Tail (Patch)
open Moment.Trial (Run Budget schedule)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Variation (Power)

variable {F : Frame} {a B C H K l r d q x b u v p M t R : ℝ} {z : Site}
    {S : Schedule F.ν B} {f g ω : Point 2 → ℝ} {n : ℕ}
    {G : Primitive.Control} {Y : Shell F.ν B G} {w : Window}
    {J : Site → ℝ} {i : Fin 3} {e : Mode}

open Equator.Quiet.Profile (Count)
open Equator.Quiet.Profile.Insertion (dyadicCost)
open Moment.Trial (Length SourceData Resources)
open Interpolate (Controlled)

variable {U E D α : ℝ}


def nearCost {ν : Construction.Mesh.Grid.Law} {B : ℝ} {G : Primitive.Control}
    (Y : Shell ν B G) :=
  4*Count.volumeCost*Y.D*Y.μ^(-(31/8:ℝ))*dyadicCost Y.η

theorem near_price (hu : Resources Y C H D E K U) (hv : nearCost Y ≤ U)
    {b : ℝ} (hc : Power U 18 b) :
    (4*Count.volumeCost*Y.D * b^2 * Y.μ^(-(31/8:ℝ)) * dyadicCost Y.η) *
      (8*K) ≤ U^40 := by
  have he := Power.base hu.base (zero_le_one.trans hu.inner.one) le_rfl
  have h₈ : Power U 1 8 := Power.const hu.base (by norm_num) (by norm_num)
  have hb := (hc.pow 2).mul (h₈.mul hu.mass)
  refine le_trans (b := nearCost Y * (b^2 * (8*K))) (le_of_eq ?_) ?_
  · unfold nearCost; ring
  refine (mul_le_mul_of_nonneg_right hv hb.nonneg).trans ?_
  exact ((he.mul hb).weaken (by norm_num : 1+(18*2+(1+1)) ≤ 40)).bound

theorem short_band (h : Packet F Y w M a q p C l) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hu : Resources Y C H D E K U) (hv : nearCost Y ≤ U)
    (hf : SourceData f g B H) (hs : Length F w ω M p U)
    (he : Active e) (hj : Bound F e J)
    (hm : Series (4*K) (partition F f g)) (hr : U ≤ R)
    (ht : t ∈ Icc (0:ℝ) (1/2)) (i : Fin 3) :
    |Trim.total F w (Trim.early F R⁻¹ (fun _ => 1)) i (arc F w a f ω g e J) t| ≤
      U^40 * R^(-Y.η) := by
  have hh := power (hu.costs U le_rfl) h.budget hB hH (F.mass f)
  have hd := near_price hu hv hh
  have hp : 100 ≤ R := by linarith only [hr,hu.base]
  have hb := inner h hH hB hf hs hu.inner.one e he hj hp ht i
  rw [early,abs_mul]
  have ht' : |partition F f g t| ≤ 8*K := (series_bound hm ht).trans_eq (by ring)
  refine (mul_le_mul hb ht' (abs_nonneg _) ((abs_nonneg _).trans hb)).trans ?_
  rw [mul_right_comm _ _ (8*K)]
  exact mul_le_mul_of_nonneg_right hd (rpow_nonneg (by linarith only [hp]) _)

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
