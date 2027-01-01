module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Small
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Take the larger of the source displacement and the polynomial
threshold as the unit for the last transfer. -/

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

structure Chart (F : Frame) {B : ℝ} {G : Primitive.Control} {S : Shell F.ν B G} (h : Rule S)
    (w : Window) (M a q p D l ε : ℝ) (f ω : Point 2 → ℝ) (z : Site) (c : Point 2)
    (A β d R H u v : ℝ) : Prop extends Fee.Stage F S w M a q p D l h.b h.C ε where
  limit : Limit h ε A β
  source : PositiveSource f B
  decay : Decay S.σ A c f
  scale : d = max β (Moment.depth c)
  law : h.T ≤ exp F.t
  box : h.W ≤ exp F.t
  mesh : h.N ≤ exp F.t
  reachSize : h.W ≤ R/unitSize d
  enoughSpace : h.N ≤ R/unitSize d
  remote : 10^16*d ≤ R
  distance : ‖F.position z‖ = R
  edgeR : R ≤ 6*w.L
  height : 1 ≤ H
  origin : |F.correction 1 0 ω| ≤ H*a
  far : |F.correction 1 z ω| ≤ H*a
  left : u ∈ Icc l w.u
  right : v ∈ Icc l w.u

namespace Chart

variable (x : Chart F h w M a q p D l ε f ω z c A β d R H u v)
include x

theorem low : β ≤ d := by rw [x.scale]; exact le_max_left ..
theorem high : depth c ≤ d := by rw [x.scale]; exact le_max_right ..
theorem wideScale : 10^16 ≤ d := x.limit.large.trans x.low
theorem size : 1 ≤ d := x.limit.unit.trans x.low
theorem long : d ≤ R := by linarith only [x.remote,x.wideScale]
theorem far_large : 1 ≤ R := x.size.trans x.long
theorem scaled : 1 ≤ unitSize d := by unfold unitSize; linarith only [x.wideScale]
theorem room : 1 ≤ R / unitSize d := h.W_pos.trans x.reachSize
theorem source_size : 1 ≤ A := x.limit.source
theorem excess : Excess h ε := x.limit.excess

theorem observer {r : ℝ} (hr : d ≤ r) (hw : r ≤ R) :
    Observer F M G.c G.cost q a r ε :=
  ⟨x.primitive,x.start,x.space,by linarith only [x.wideScale,hr],
    hw.trans ((by linarith only [x.edgeR,x.far_large] : R ≤ 8*w.L).trans x.end_time),
    x.slice.size,G.cost_pos.le,⟨x.small.1,x.small.2.trans x.rate⟩,x.limit.observer.trans
      (rpow_le_rpow x.limit.pos.le (x.low.trans hr) x.excess.small.1.le)⟩

theorem watch : Watch F a R ε := (x.observer x.long le_rfl).watch

theorem large_unit (hf : PositiveSource g B) (hg : g ≤ f) :
    Unit.Large F z g (scalar F a) B (unitSize d) R (price ε R) h.C := by
  have ht : 2*depth c ≤ unitSize d := by unfold unitSize; linarith only [x.wideScale,x.high]
  have hs := dilute x.decay x.source_size ht (x.limit.band_cost x.low)
  have hw := x.watch
  have hh := (hw.guard _ ⟨by unfold hole; linarith only [x.wideScale,x.long],le_rfl⟩).2.2.1
  exact ⟨hf,x.cap,x.scaled,(hs.mono hg x.scaled).sparse (x.limit.valid x.low).2,
    x.fixed.ready.time,x.fine,h.allow,h.cost,hw.distant,hh,hw.final,x.distance⟩

theorem route (hf : PositiveSource g B) (hg : g ≤ f) :
    Reach F z g (scalar F a) B (unitSize d) R (price ε R) h.C h.t h.K h.W :=
  ⟨x.large_unit hf hg,S.P.free,h.passage,x.box,x.reachSize⟩

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
