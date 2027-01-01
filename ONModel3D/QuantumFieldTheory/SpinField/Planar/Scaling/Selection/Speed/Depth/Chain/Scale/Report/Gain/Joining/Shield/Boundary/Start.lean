module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Prefix

/-! The unprojected linear part can be visible outside the domain only at a singleton. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seed source allowance)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {o : Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

variable (F₀ : Panel X₀ z g o hp curve M P D) (c : Inputs o) (W : Finset Site)
    (N : ℕ) {t : ℝ}

local notation "v₀" => F₀.vector (stop N) t (c,some W)
local notation "Y" => F₀.array (stop N) t (c,some W)

open Acceleration.Euclidean (allowance_le beginData seriesAt)

theorem exterior (ht : F₀.Controlled t) (X : Finset Site) (hx : X.card ≠ 1) (he : ¬ X ⊆ W) :
    Bundle.view X₀.F u r (q^2) X (Y 0) = 0 := by
  rw [(F₀.stopped ht (c,some W) N).1,view_outside X₀ z g o hp.one c t v₀ he]
  by_cases hX : 2 ≤ X.card
  · rw [Bundle.view,dite_eq_left hX,Bundle.higher_apply]
    change (Bundle.weight (q^2) X)⁻¹ • (0 : Support.Space X₀.F u r X) = 0
    exact smul_zero _
  rw [Bundle.view,dite_eq_right hX,dite_eq_right hx]
  rfl

theorem of_radius (ht : F₀.Controlled t)
    (hi : ‖(t,v₀)‖ₑ < (seed X₀ z g (o.path c t) hp.one).series.terms.radius)
    (hI : ‖(t,v₀)‖ₑ < (allowance X₀ (o.path c t) : ℝ≥0∞))
    (hy : ∀ l, ‖((0:ℝ),Bundle.prepare X₀ r n curve t (Y l))‖ₑ <
      (Draw.expansion g η hp).series.terms.radius) :
    F₀.Prefix c W N t := by
  obtain ⟨hfirst,hl,_⟩ := F₀.stopped ht (c,some W) N
  refine ⟨ht,?_,F₀.exterior c W N ht,?_,fun l h X S hS hX => ?_⟩
  · intro X hX hW
    rw [hfirst,view_seed X₀ z g o hp.one c t v₀ hW,seriesAt,
      (seed X₀ z g (o.path c t) hp.one).evaluation hX.1 _ _ hi]
    change ((beginData X₀ z g (o.path c t)).terms X).sum (t,v₀) = _
    rw [Bundle.StartData.terms,dite_eq_left (show (beginData X₀ z g (o.path c t)).keep X from hX)]
    have hm : (t,v₀) ∈ Metric.eball 0
        (((o.path c t).insertion X hX).recipe (source X₀ z g)).series.radius := by
      simpa using hI.trans_le (allowance_le X₀ z g (o.path c t) hX)
    exact ((((o.path c t).insertion X hX).recipe (source X₀ z g)).series.hasSum hm).mapL
      (Bundle.extend X₀.F r g.room X) |>.tsum_eq
  · intro l h X hX
    rcases Finset.eq_empty_or_nonempty X with rfl | hn
    · simp [Bundle.view]
    cases l with
    | zero =>
      by_cases hW : X ⊆ W
      · rw [hfirst,view_seed X₀ z g o hp.one c t v₀ hW,seriesAt,
          (seed X₀ z g (o.path c t) hp.one).evaluation hn _ _ hi]
        change ((beginData X₀ z g (o.path c t)).terms X).sum (t,v₀) = _
        rw [Bundle.StartData.terms,dite_eq_right
          (show ¬ (beginData X₀ z g (o.path c t)).keep X from hX)]
        simp [FormalMultilinearSeries.sum]
      refine F₀.exterior c W N ht X ?_ hW
      intro he
      obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp he
      exact hX (Register.singleton_connected g.geometry.positive.le i)
    | succ l =>
      have hh (D : Marked) (hc : Draw.Cluster m H D.2)
          (he : Draw.output m D.2 = X) : False := hX (he ▸ hc.2)
      have hS : Covers m H X ∅ := fun D hc he => (hh D hc he).elim
      rw [hl l h,Draw.advance,Multi.substitute,Draw.evaluation g η hp hS hn _ (hy l)]
      exact Finset.sum_eq_zero fun i _ => by
        obtain ⟨_,hc,he⟩ := Draw.mem_choices.mp i.property
        exact (hh i.val hc he).elim
  rw [hl l h]
  exact Draw.evaluation g η hp hS hX _ (hy l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel
end
