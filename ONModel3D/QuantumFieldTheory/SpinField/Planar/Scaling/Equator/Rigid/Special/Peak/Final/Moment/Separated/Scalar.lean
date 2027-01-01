module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Separated.Dose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Connection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge each scalar on the small aperture wall using its primitive price. The original normalization is restored before the two-wall comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated

open Filter Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Tail
open Price (Hole Paid)

variable {F : Frame} {X Y : Observable} {f g : Point 2 → ℝ}
    {z j : Site} {A B C D J K L M P R k u v w : ℝ}
open Stress.Fixed.Construction
open Gap.Infinity (reduced)
open Source.Tail.Outer (hole index)
variable {r : ℝ} {ν : Mesh.Grid.Law}
variable {a p α δ t E T U V H : ℝ}
open Asymmetric (vacuum)
open Source.Expansion renaming raw → rawValue
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Tail.Remove (Observer Watch)
open Source.Lattice (siteAt)
open Asymmetric (Decay)
variable {G : Primitive.Control} {S : Shell F.ν B G} {l q m σ : ℝ}
    {ω : Point 2 → ℝ} {c : Point 2}

theorem watch {W : Source.Lattice.Window} (h : Packet F S W M a q p D l) (hs : Sector F c z r)
    (hr : r ≤ 4*W.L) (hq : p ≤ δ) (hg : G.cost*10^33 ≤ r^δ)
    (ht : exp (-(G.c*M)) ≤ 1/100000) : Watch F a r δ := by
  have hu := (hr.trans h.large).trans
    (exp_le_exp.mpr (by linarith only [mul_nonneg G.rate.le h.depth] :
      G.c*M/4 ≤ G.c*M))
  exact Observer.watch ⟨h.primitive,hs.time,ht,by linarith only [hs.size],hu,h.slice.size,
    G.cost_pos.le,⟨h.small.1,h.small.2.trans hq⟩,hg⟩

theorem of_watch (h : Watch F a r δ) (ha : 0 < a) (hs : Layout F z j r) :
    Holes F z (hole r) (a*r^(-3+2*δ)) := by
  have hh := h.guard _ ⟨by unfold hole; linarith only [hs.size],le_rfl⟩
  have he : a • Source.Reference.scalar F a = F.A := smul_inv_smul₀ ha.ne' _
  refine hs.holes ?_ ?_ ?_
  · rw [← he]; exact hh.2.1.smul a
  · rw [← he]; exact fun _ _ e => congrArg (a * ·) (hh.2.2.1 e)
  rw [← he,prediction_smul,abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left h.final ha.le

theorem Holes.paid (h : Holes F z (hole r) P) (hp : F.Ready S.P l)
    (hf : PositiveSource f B) (hr : 10^10 ≤ r) (j : Site) :
    Paid (F.region j (r/10^7)) (F.site f) (F.mask (hole r) j f (shift j F.A)) (S.P.A*P) := by
  let Y : Hole := ⟨j,index F r,F.A,h.large,h.bounded,h.support⟩
  have he := h.fits Y rfl
  have hl : l ≤ hole r := by unfold hole; linarith only [hp.small,hr]
  have hs := hp.smooth
  refine Paid.extend ?_ (F.region_mono j (by unfold hole; linarith only [hr] : hole r ≤ r/10^7))
  refine Frame.mask_restore hs hf (Frame.covers_removed hs hp.large
    ((hp.radius.trans hp.room).trans hl) _ _) ?_
  exact (S.P.wall.alone Y (he.inside hs) (Frame.site_nonneg hs (hf.blank F _ j).nonneg)
    (he.blank_zero hs h.radius)).mono (mul_le_mul_of_nonneg_left h.price S.P.wall.pos.le)

theorem tiny (ha : 1 ≤ A) (hr : 1 ≤ r) (he : 32*A ≤ r) :
    32*A*r^(-(17/4:ℝ)) ∈ Ioc (0:ℝ) 1 ∧ 32*A*r^(-(17/4:ℝ))*r^3 ≤ 1 := by
  have hp := zero_lt_one.trans_le hr
  have ha' := zero_lt_one.trans_le ha
  have hh : 32*A*r^(-(17/4:ℝ))*r^3 ≤ 1 := by
    rw [mul_assoc,← rpow_natCast,← rpow_add hp]
    refine (mul_le_mul he (rpow_le_rpow_of_exponent_le hr
      (show -(17/4:ℝ)+(↑(3:ℕ):ℝ) ≤ -1 by norm_num)) (by positivity) hp.le).trans_eq ?_
    rw [rpow_neg_one,mul_inv_cancel₀ hp.ne']
  exact ⟨⟨by positivity,(le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)).trans hh⟩,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Separated
end
