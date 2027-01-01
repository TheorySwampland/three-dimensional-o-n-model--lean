module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Observation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Couple the same support and prediction data to the normalized core
and to every larger truncation. -/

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

variable {Q : ℝ}

structure Focus (F : Frame) (z : Site) (f f₀ : Point 2 → ℝ) (c : Point 2)
    (Y : Observable) (d J R M σ A C H P p K W : ℝ) : Prop
    extends Weak F z f f₀ c d J R M σ A C H where
  joint : Joint F d (core F c d J f) H
  remoteMark : Distant F R Y P
  support : DependsOn Y (box (index F R) : Set Site)
  price : prediction Y (index F R) ≤ P
  passage : Passage F.ν p K W
  cost : 1 ≤ K
  threshold : 1 ≤ W
  ready : W ≤ exp F.t
  space : W ≤ R/unitSize d

namespace Focus

variable (h : Focus F z f f₀ c Y d J R M σ A C H P p K W)
include h

theorem reach : Reach F z f₀ Y M (unitSize d) R P C p K W :=
  ⟨⟨h.source,h.cap,h.scale,h.light.sparse h.valid.2,h.time,h.smooth,h.allow,h.largeCost,
    h.remoteMark,h.support,h.price,h.distance⟩,h.free,h.passage,h.ready,h.space⟩

theorem relative (hx : Observation F d X V) (he : Enclosed F (unitSize d) z R f₀ X V)
    (hp : Paid (wall F d) (F.site (core F c d J f))
      (X*(F.weight (remnant F z f f₀ c d J R)-1)) (V*H)) :
    |Source.Expansion.raw F (field F R z f₀) (X*shift z Y)/F.mass f -
        Gap.pairing F.ν X (shift z Y)| ≤ (C+3)*K*V*H*P*(R/unitSize d)^(-p) := by
  have hm := Frame.mass_one h.free h.smooth.1 h.base.toCompactSource h.base.nonneg
  have hj := hx.joint h.joint h.valid.1.le (zero_le_one.trans hm) h.mass
  have hb : Block F z f₀ (core F c d J f) X Y M (unitSize d) R P C p K W V (F.mass f) H :=
    ⟨h.reach,h.cost,h.threshold,h.length,h.valid,h.light,he,Frame.mass_mono h.free h.smooth.1
      h.source.toCompactSource h.original.toCompactSource h.source.nonneg h.bounded,
      h.base,h.mass,h.change,hx.scalar,hx.support,hx.price,hj.1,hj.2,h.cover,hp⟩
  exact hb.relative

end Focus

theorem Focus.single (h : Focus F z f f c Y d J R M σ A C H P p K W) :
    |F.mean f (F.mask (hole R) z f (shift z Y))| ≤ (C+3)*K*H*P*(R/unitSize d)^(-p) := by
  have hh := h.relative (unit_observation h.length h.large h.smooth)
    (enlarge (Remove.Charged.unit F f z R le_rfl) h.scale) h.unit_price
  have he := (Construction.Displacement.shift_mean h.free h.remoteMark.reading.bounded.1 z).trans
    h.remoteMark.reading.mean_zero
  have hi : Gap.pairing F.ν 1 (shift z Y) = 0 := by simpa [Gap.pairing] using he
  rw [hi,one_mul,sub_zero,mul_one] at hh
  change |Source.Expansion.raw F f _ / F.mass f| ≤ _
  rw [Source.Expansion.remove h.smooth.1 h.original.toCompactSource]
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
