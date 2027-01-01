module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Tariff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rescale the point before applying the two-mark screening estimate.
This preserves the different short-distance costs of the two marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Rate Pricing Edge cut cut_zero cut_mem cut_one)
open Equator.Quiet.Profile.Price (Paid)
open Equator.Quiet.Profile.Transport
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Source.Representation
open Source.Expansion (Schedule affine Series actual corrected)
open Source.Insertion (cov)
open Source.Lattice (siteAt)

variable {q t l a d u H L E J N : ℝ} {x : Point 2} {g ω : Point 2 → ℝ}
    {Y Z : Observable} {j : Site}

variable {G : Rig F.ν}
open Equator.Quiet.Profile.Insertion
open Source.Expansion (counter_le counter_nonneg)
open Source.Cloud (cov_smul cov_sub)

namespace Pair

variable (h : Pair F w G a q t b d x) (hk : Tariff G K)
include h hk

theorem exterior {β : ℝ} (hf : Local G f) (hg : Local G g) (hl : f ≤ g)
    (hR : 1 ≤ R) (hA : 1 ≤ A) (hx : ‖F.position (siteAt F x)‖ + 1 ≤ A)
    (he : ∀ y, ‖y‖ ≤ 6*R*A → g y = f y)
    (hs : Placement F A R β K m f) :
    |reading F w a x g-reading F w a x f| ≤ K/R^m * ((K+2)*K^2) * b^(-(31/8:ℝ)) := by
  let c := b^(19/8:ℝ)
  have hc : 0 < c := rpow_pos_of_pos h.pos _
  have hp := h.pos
  have hd := h.pos.trans_le h.le
  have hr : 4*w.u ≤ 6*R*A := by
    linarith only [one_le_mul_of_one_le_of_one_le hR hA,h.innerWall,h.le,h.small]
  have ho := he 0 (by rw [norm_zero]; linarith only [h.prepared.positive,h.inner,hr])
  have hv : F.removed w.u 0 g = F.removed w.u 0 f := by
    funext y
    rw [Frame.removed,Frame.removed,Frame.position_zero,sub_zero]
    rcases le_or_gt (4*w.u) ‖y‖ with hy|hy
    · rw [cut_zero (h.prepared.positive.trans_le h.inner) hy,mul_zero,mul_zero]
    rw [he _ (hy.le.trans hr)]
  have hi : actual F a w.u 0 0 g = actual F a w.u 0 0 f := by
    rw [Source.Expansion.actual,Source.Expansion.actual,Source.Cloud.leg,Source.Cloud.leg,Frame.insert,Frame.insert,hv,
      Frame.position_zero,ho]
  have hy : Paid (F.region (siteAt F x) d) (F.site f) (c⁻¹ • F.point x)
      (K*b^(-(25/8:ℝ))) := by
    refine ((h.right hk hf).smul c⁻¹).mono (le_of_eq ?_)
    rw [abs_of_pos (inv_pos.mpr hc),show -(25/8:ℝ) = -(19/8:ℝ) + -(3/4:ℝ) by norm_num,
      rpow_add hp,rpow_neg hp.le (19/8:ℝ)]
    unfold c
    ring
  have hz := h.left hk hg
  rw [hi] at hz
  have hm : G.np ≤ ⌈8*d*exp F.t⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine h.boxes.trans (le_trans ?_ (Nat.le_ceil _))
    exact mul_le_mul_of_nonneg_right (by linarith only [h.lower,hd]) (exp_pos _).le
  have hh := Source.Strong.change hs G.V.P.free hf.source hg.source hl
    hR hA he G.packing hm hd h.small h.large hx h.count h.gap (h.left hk hf) hy hz
  have h₁ (u : Point 2 → ℝ) : F.covariance u (actual F a w.u 0 0 f) (c⁻¹ • F.point x) =
      c⁻¹ * cov F u (actual F a w.u 0 0 f) (F.point x) := by
    change cov F u _ _ = _
    rw [Source.Insertion.cov_comm,cov_smul,Source.Insertion.cov_comm]
  rw [h₁,h₁,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc] at hh
  unfold reading
  rw [hi]
  have hK := hk.pos
  refine hh.trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add hk.pack le_rfl) (sq_nonneg _))
    (by positivity : 0 ≤ K/R^m)) hc.le).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hp.le]
  have hn : c * b^(-(25/8:ℝ)*(2:ℕ)) = b^(-(31/8:ℝ)) := by
    unfold c
    rw [← rpow_add hp]
    norm_num
  rw [← hn]
  ring

end Pair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
