module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Concentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Charge the normalized error of either scalar at its own aperture.
The central point has a fixed charge, even when the source vanishes there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

open Fee (masked)
open Source.Reference (scalar)
open Source.Tail.Remove (Watch Observer Charged)
variable {S : Shell F.ν B G} {ε δ' p' r₀ N Q : ℝ}

variable {h : Rule S}

namespace Chart

variable (x : Chart F h w M a q p D l ε f ω z c A β d R H u v)
include x

theorem sizeR : 10^10 ≤ R := by linarith only [x.long,x.wideScale]

theorem exteriorWidth : R ≤ 8*w.L := by linarith only [x.edgeR,x.sizeR]

theorem pair : F.Pairing f z (R/10^7) (R/10^7) S.D :=
  Fee.pair x.toPacket x.source x.separation (by linarith only [x.sizeR]) x.distance.ge

theorem charged : Charged F f z (leg F a u 0 f ω) (β*H) R := by
  have h₀ := x.fixed.charged x.source ⟨x.left.1,x.left.2.trans x.small_sensor⟩
    (zero_le_one.trans x.source_size) (regular x.decay x.source_size x.opening.small _)
    x.height x.origin (by linarith only [x.sizeR] : 10^8 ≤ R) x.distance false
  have he := mul_le_mul_of_nonneg_right x.limit.localPrice (zero_le_one.trans x.height)
  exact ⟨h₀.here.mono he,fun s hs => (h₀.inner s hs).mono he⟩

theorem point (hg : PositiveSource g B) :
    Paid (F.region 0 (1/10^9)) (F.site g) (F.point 0) β := by
  have hl := x.aperture.trans (x.inner.trans x.small_sensor)
  have ht := x.fixed.ready.extend (hl.trans x.fixed.margin)
    (by linarith only [x.opening.inner])
  have hp := ht.paid_magnetic hg 0
  rw [Frame.position_zero] at hp
  exact (hp.extend (F.region_mono 0 x.opening.inner)).mono x.limit.point

theorem magnetic : Charged F f z (F.point 0) β R :=
  ⟨x.point x.source,fun s _ => x.point ((x.source.blank F (hole R) z).removed F s 0)⟩

theorem replace {y : Site} (hg : PositiveSource g B) (hr : 10^10 ≤ r) (he : r ≤ R)
    (hd : Fee.Dose F g y r (dose A r) S.σ)
    (hc : |F.correction 1 y ω| ≤ H*a) (ht : t ∈ Icc l w.u) :
    Paid (F.region y (r/10^7)) (F.site g)
      (leg F a t y g ω - masked F a r y g) (β*H*result ε r) := by
  have hh := Moment.charge x.cap x.toPacket x.control x.unit x.opening x.enough
    x.small_sensor x.margin le_rfl x.rate le_rfl hr (he.trans x.exteriorWidth)
    hd.interval hd.volume hg hd.field hd.slope x.height hc ht
  exact (Fee.restore_charge x.slice.size hh).mono
    (x.limit.error (zero_le_one.trans x.height) (by linarith only [hr]))

theorem distant :
    Paid (F.region z (R/10^7)) (F.site f)
      (leg F a v z f ω - masked F a R z f) (β*H*result ε R) :=
  x.replace x.source x.sizeR le_rfl
    (far_dose x.decay x.source_size (x.limit.dose.trans (x.low.trans x.long))
      (by linarith only [x.high,x.remote,x.wideScale]) x.distance) x.far x.right

theorem farMask :
    Paid (F.region z (R/10^7)) (F.site f) (masked F a R z f) (S.P.A*price ε R) :=
  x.toStage.paid (by linarith only [x.sizeR]) x.exteriorWidth
    (x.limit.observer.trans (rpow_le_rpow x.limit.pos.le (x.low.trans x.long)
      x.excess.small.1.le)) x.source z

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
