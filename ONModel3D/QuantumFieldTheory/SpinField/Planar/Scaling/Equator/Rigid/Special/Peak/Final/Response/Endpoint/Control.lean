module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Endpoint.Early
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Real arcs with a magnetic endpoint have the same type of
approximation as a pair of scalar insertions. -/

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


theorem control (h : Packet F Y w M a q p C l) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hu : Resources Y C H D E (Y.P.C^2) U) (hv : nearCost Y ≤ U)
    (hn : 80 ≤ (n:ℝ)*(Y.σ/2)) (hα : 0 < α) (hq : q ≤ 1/8)
    (hf : SourceData f g B H) (hs : ∀ R ≥ U, Length F w ω M p R)
    (hw : Patch F Y.P f g (F.mass f)) (he : Active e) (hj : Bound F e J)
    (hl : Tails F w a f ω g e J i U E α) :
    let N : ℝ := (53+14*n:ℕ)
    Controlled (50000*(U^40)^(N+4)) ((N+4)/min Y.η α)
      (fun t => read F w a (affine f g (t/2)) ω J i e * partition F f g t) := by
  intro N
  have hU := hu.inner.one
  have ht : U ≤ U^40 := le_self_pow₀ hU (by norm_num)
  have hC := hU.trans ht
  have hη : min Y.η α ∈ Ioc (0:ℝ) 1 :=
    ⟨lt_min Y.small.1 hα,(min_le_left ..).trans (Y.small.2.trans (by norm_num))⟩
  have hN : 1 ≤ N := by unfold N; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hm : Series (4*Y.P.C^2) (partition F f g) := hw.square_normalized rfl
  rw [show (fun t => read F w a (affine f g (t/2)) ω J i e * partition F f g t) =
    Trim.total F w (fun _ => 1) i (arc F w a f ω g e J) from funext (fun _ => total.symm)]
  refine Trim.bound (h.depth.trans h.time) (fun _ => abs_one.le) hC hη hN ?_ ?_ ?_
  · intro R hr z hz
    have hr' := ht.trans hr
    exact site h hB hH hf (hs R hr') hz hw
      ((by simpa only [pow_one] using hu.mass.bound : Y.P.C^2 ≤ U).trans hr')
      (hu.costs R hr') hn hq hj
  · intro R hr t ht'
    have hr' := ht.trans hr
    have hb := short_band h hB hH hu hv hf (hs U le_rfl) he hj hm hr' ht' i
    exact hb.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (hU.trans hr')
      (neg_le_neg (min_le_left ..))) (pow_nonneg (zero_le_one.trans hU) _))
  intro R hr t ht'
  have hr' := ht.trans hr
  have hb := hl.trim hm hr' ht'
  have h₈ : Power U 1 8 := Power.const hu.base (by norm_num) (by norm_num)
  have he' := (h₈.mul hu.mass).mul hu.outer
  exact hb.trans (mul_le_mul (he'.weaken (by norm_num : 1+1+1 ≤ 40)).bound
    (rpow_le_rpow_of_exponent_le (hU.trans hr') (neg_le_neg (min_le_right ..)))
    (rpow_nonneg (zero_le_one.trans (hU.trans hr')) _) (pow_nonneg (zero_le_one.trans hU) _))

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
