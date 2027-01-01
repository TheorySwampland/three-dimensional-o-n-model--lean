module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Extension

/-! Select an analytic family preserving the homogeneous and signed sectors. The linear preparation precedes all choices of insertion or stopping mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seriesAt seed tilt tilt_bound BlockDepth Operations seed_homogeneous)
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

def Prepared (w : Collar X₀.F u r (r*δ/10) a) (n : ℕ) (P D : ℝ) : Prop :=
  ∃ d₀ : Data (Sheet Site E) (Sheet Site L), d₀.Bounds P (B^(a+n)) D d ∧
    d₀.J = Bundle.repeatAlong id z.Y.J ∧ (∀ j, d₀.A j = Bundle.forward w X₀.m m n) ∧
    Sustains d₀ (Bundle.flat Site E) (Bundle.flat Site L) ∧
    ∀ sp : Flow.Spectrum Q Δ, Sustains d₀ (singles X₀.F u η) (inputs sp p).toAddSubgroup

theorem choose_atlas (w : Collar X₀.F u r (r*δ/10) a) (hd : BlockDepth X₀ w M m n C P D)
    (hr : Prepared X₀ z w n P D)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (cv : Scalar.Cover (seriesAt X₀ z g o hp.one)) :
    Nonempty (Atlas X₀ z g o hp curve M P D) := by
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  obtain ⟨d₀,hb,hj,hs,hm,hv⟩ := hr
  have hl := Draw.real X₀ g hp curve h₀ ha w (seed X₀ z g o.base hp.one).series
    (Euclidean.first X₀ z g o.base hp.one)
  obtain ⟨R,c,s',r',⟨f⟩⟩ := Scalar.multi hl hb hd.one hd.budget hj hs cv
    (fun i => (seed X₀ z g (o.path i 0) hp.one).series) (fun _ => rfl)
    (fun i => Acceleration.Euclidean.first X₀ z g (o.path i 0) hp.one) (Draw.advance_analytic X₀ g hp curve h₀ ha)
  exact ⟨⟨c,s',r',d₀.adjoin (fun _ => R),hm.adjoin Bundle.homogeneous_enlarge _,
    fun sp => (hv sp).adjoin (Turn.extend _ _ _ _ _) _,f⟩⟩

theorem atlases (w : Collar X₀.F u r (r*δ/10) a) (hd : BlockDepth X₀ w M m n C P D)
    (hr : Prepared X₀ z w n P D) :
    ∀ᶠ q in atTop, ∃ hp : Acceleration.Cluster.Paid X₀.F η a m H ((B^(a+n))^(3-d)) q,
      ∀ o : Program X₀.F r H δ η θ C, Scalar.Cover (seriesAt X₀ z g o hp.one) →
      ∀ curve : ℝ → Table.Map X₀.F.Tone, curve 0 = X₀.base → AnalyticAt ℝ curve 0 →
        Nonempty (Atlas X₀ z g o hp curve M P D) := by
  filter_upwards [Acceleration.Cluster.payment X₀.F η a m H (Real.rpow_pos_of_pos hd.budget.pos (3-d))]
    with q hq
  exact ⟨hq,fun o cv curve h₀ ha => choose_atlas X₀ z g o hq curve w hd hr h₀ ha cv⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
