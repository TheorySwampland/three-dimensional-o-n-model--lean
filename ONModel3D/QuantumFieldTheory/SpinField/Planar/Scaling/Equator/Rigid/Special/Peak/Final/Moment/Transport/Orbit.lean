module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Target
import Mathlib.Tactic.Ring

/-! Subtract the original vacuum on every radial shell before passing to the distant wall. -/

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

namespace Wall

variable (h : Wall F S r R)
include h


open Asymmetric (vacuum)

theorem orbit (hz : F.Radial r Z) (i : Fin 3) :
    ∑ z ∈ Count.annulus (Count.inner (exp F.t) r), F.ringMoment Z i z * vacuum F z = 0 := by
  let n := Count.inner (exp F.t) r
  have hp := hz.polar h.cubic n
  have hv := vectorLayer_reading S.P.free (Count.inner_bounds h.room).1 h.scalar.bounded
    h.support hp
  have he := (hv i).mean_zero
  rw [Frame.vectorLayer_sum] at he
  have hi (z : Site) : Integrable (F.ringMoment Z i z • F.interaction z) F.ν.toMeasure :=
    (((h.scalar.bounded.translate z).mul h.scalar.bounded).smul _).integrable _
  simp only [Finset.sum_apply] at he
  rw [integral_finsetSum _ (fun z _ => hi z)] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,vacuum,Frame.interaction,mul_comm F.A]

theorem radial (hz : F.Radial r Z) (i : Fin 3)
    (ha : Local F S.P f l R d L) (hl : l ≤ S.W*r)
    (hH : 0 ≤ H) (ht : Last F f R H) (hq : 0 ≤ Q)
    {Y : Site → ℝ} (hj : ∀ z, ‖F.position z‖ ∈ Icc r (2*r) →
      |Y z - F.mean f (F.mask (S.W*r) 0 f (F.interaction z))| ≤ Q) :
    |∑ z ∈ Count.annulus (Count.inner (exp F.t) r),
      F.ringMoment Z i z * (Y z - vacuum F z)| ≤
      2*Count.volumeCost*r^4*Q +
        spend S.P L (power S) d R H * (g.polarCost * S.Z * r^4 * terminal F S r R) := by

  simp only [mul_sub,Finset.sum_sub_distrib,h.orbit hz i,sub_zero]
  have ha' := hz.approximation h.positive h.room ha.ready.smooth ha.source h.scalar.bounded hq hj i
  have ht' := (h.layer hz i).mean ha hl h.order (power_mem S) hH ht
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub ..).trans ha')).trans
    (add_le_add le_rfl ht')

end Wall
end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
