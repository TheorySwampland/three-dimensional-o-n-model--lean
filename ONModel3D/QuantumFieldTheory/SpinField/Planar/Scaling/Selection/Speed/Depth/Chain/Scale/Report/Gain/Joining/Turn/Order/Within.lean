module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Order.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Uniform

/-! Choose one real neighborhood on which the initial and
packet series give exact readings up to every stopping depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Acceleration
open Acceleration.Euclidean (limit_scale allowance_pos allowance_le seed_radius same_allowance beginData)
open Acceleration.Euclidean (Program Inputs seed tilt source)
open scoped Topology

open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

open Network.Eliminate (low)
open Calibration.High (Supply)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Bundle (Activity Sheet)
open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

local notation "E" => Mass X₀.F u
local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable (o : Program X₀.F r H δ η θ C)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

local notation "Input" => Sheet Site L
local notation "Output" => Activity X₀.F u r

namespace Atlas

variable {X₀ z g o hp curve}

variable (F₀ : Atlas X₀ z g o hp curve M P D) {t : ℝ}

theorem prefixes (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ (c : Inputs o) (N : ℕ), F₀.Prefix c N t := by
  let K := F₀.costBound
  have ht : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using continuous_norm.tendsto (0:ℝ)
  have hh : Tendsto (fun t : ℝ => K*‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul K
  have hv : Tendsto (fun t : ℝ => max ‖t‖ (K*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa only [max_self] using ht.max hh
  have hu : ContinuousAt (Bundle.prepare X₀ r n curve) 0 :=
    (Bundle.prepare_analytic X₀ h₀ ha).continuousAt
  have hT : Tendsto (fun t : ℝ => ‖Bundle.prepare X₀ r n curve t‖*(K*‖t‖))
      (𝓝 0) (𝓝 0) := by simpa only [mul_zero] using hu.tendsto.norm.mul hh
  filter_upwards [F₀.controlled,
    limit_scale hv (ENNReal.coe_pos.mpr (seed X₀ z g o.base hp.one).cutoff_pos),
    limit_scale hv (ENNReal.coe_pos.mpr (allowance_pos X₀ o.base)),
    limit_scale hT (Draw.expansion g η hp).series.radius] with t hc h₁ h₂ h₃ c N
  let v := F₀.vector (stop N) t c
  let y := F₀.array (stop N) t c
  have hx : ‖(t,v)‖ₑ ≤ ENNReal.ofReal (max ‖t‖ (K*‖t‖)) := by
    rw [← ofReal_norm,Prod.norm_def]
    exact ENNReal.ofReal_le_ofReal (max_le_max le_rfl (F₀.branch.input_le hc.1.disk _ _))
  have hi := (hx.trans_lt h₁).trans_le (seed_radius X₀ z g o.base hp.one (o.bound c t))
  rw [← same_allowance X₀ o.base (o.bound c t)] at h₂
  have hy (l : ℕ) : ‖((0:ℝ),Bundle.prepare X₀ r n curve t (y l))‖ₑ <
      (Draw.expansion g η hp).series.terms.radius := by
    refine lt_of_le_of_lt ?_ h₃
    rw [← ofReal_norm,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ c).trans
      (F₀.branch.common_le hc.1.disk (stop N) l)
  obtain ⟨hfirst,hl,_⟩ := F₀.stopped hc c N
  refine ⟨hc,fun X hX => ?_,?_,fun l h X S hS hX => ?_⟩
  · rw [hfirst,(seed X₀ z g (o.path c t) hp.one).evaluation hX.1 _ _ hi]
    change ((beginData X₀ z g (o.path c t)).terms X).sum (t,v) = _
    rw [Bundle.StartData.terms,dite_eq_left (show (beginData X₀ z g (o.path c t)).keep X from hX)]
    have hm : (t,v) ∈ Metric.eball 0
        (((o.path c t).insertion X hX).recipe (source X₀ z g)).series.radius := by
      simpa using (hx.trans_lt h₂).trans_le (allowance_le X₀ z g (o.path c t) hX)
    exact ((((o.path c t).insertion X hX).recipe (source X₀ z g)).series.hasSum hm).mapL
      (Bundle.extend X₀.F r g.room X) |>.tsum_eq
  · intro l h X hX
    rcases Finset.eq_empty_or_nonempty X with rfl | hn
    · simp [Bundle.view]
    cases l with
    | zero =>
      rw [hfirst,(seed X₀ z g (o.path c t) hp.one).evaluation hn _ _ hi]
      change ((beginData X₀ z g (o.path c t)).terms X).sum (t,v) = _
      rw [Bundle.StartData.terms,dite_eq_right
        (show ¬ (beginData X₀ z g (o.path c t)).keep X from hX)]
      simp [FormalMultilinearSeries.sum]
    | succ l =>
      have hh (D : Marked) (hc : Draw.Cluster m H D.2)
          (he : Draw.output m D.2 = X) : False := hX (he ▸ hc.2)
      have hS : Draw.Covers m H X ∅ := fun D hc he => (hh D hc he).elim
      rw [hl l h,Draw.advance,Multi.substitute,Draw.evaluation g η hp hS hn _ (hy l)]
      exact Finset.sum_eq_zero fun i _ => by
        obtain ⟨_,hc,he⟩ := Draw.mem_choices.mp i.property
        exact (hh i.val hc he).elim
  rw [hl l h]
  exact Draw.evaluation g η hp hS hX _ (hy l)

end Atlas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
