module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Finite

/-! The finite layer uses the actual marked sum. A disconnected output has no such term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Acceleration
open Acceleration.Euclidean (Operations seed source)

open Filter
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
open Menu (Column Signal)
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable (o : Operations X₀.F r H δ η θ C)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

open scoped NNReal
variable {ρ t : ℝ} {v₀ : Sheet Site (low Q Δ p)} {Y₀ : ℕ → Activity X₀.F u r}
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

theorem Trajectory.layer (b : Trajectory X₀ z g o hp curve K ρ t v₀ Y₀) (l : ℕ)
    (h₃ : ‖((0:ℝ),Bundle.prepare X₀ r n curve t (Y₀ l))‖ₑ <
      (Draw.expansion g η hp).series.terms.radius)
    {S : Finset (Finset Site)} (hS : Draw.Covers m H X S) (hx : X.Nonempty) :
    Bundle.view X₀.F u r (q^2) X (Y₀ (l+1)) =
      ∑ i : ↥(Draw.choices m H S X),
        Draw.selected g η q (Bundle.prepare X₀ r n curve t (Y₀ l)) i := by
  rw [b.step]
  exact Draw.evaluation g η hp hS hx _ h₃

theorem Trajectory.absent (b : Trajectory X₀ z g o hp curve K ρ t v₀ Y₀) (l : ℕ)
    (h₃ : ‖((0:ℝ),Bundle.prepare X₀ r n curve t (Y₀ l))‖ₑ <
      (Draw.expansion g η hp).series.terms.radius) (hX : ¬ Connected H X) :
    Bundle.view X₀.F u r (q^2) X (Y₀ (l+1)) = 0 := by
  rcases Finset.eq_empty_or_nonempty X with rfl | hx
  · simp [Bundle.view]
  have hh (D : Marked) (hc : Draw.Cluster m H D.2)
      (he : output m D.2 = X) : False := hX (he ▸ hc.2)
  have hS : Draw.Covers m H X ∅ := fun D hc he => (hh D hc he).elim
  rw [b.step,Draw.advance,Multi.substitute,Draw.evaluation g η hp hS hx _ h₃]
  exact Finset.sum_eq_zero fun i _ => by
    obtain ⟨_,hc,he⟩ := Draw.mem_choices.mp i.property
    exact (hh i.val hc he).elim

structure Reading (t : ℝ) (v₀ : Sheet Site L) (Y₀ : ℕ → Activity X₀.F u r) : Prop where
  initial : ∀ X (hX : Connected H X), Bundle.view X₀.F u r (q^2) X (Y₀ 0) =
    Bundle.extend X₀.F r g.room X
      (((o.insertion X hX).recipe (source X₀ z g)).series.sum (t,v₀))
  absent : ∀ l X, ¬ Connected H X → Bundle.view X₀.F u r (q^2) X (Y₀ l) = 0
  layer : ∀ l X S, Draw.Covers m H X S → X.Nonempty →
    Bundle.view X₀.F u r (q^2) X (Y₀ (l+1)) =
      ∑ i : ↥(Draw.choices m H S X),
        Draw.selected g η q (Bundle.prepare X₀ r n curve t (Y₀ l)) i


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
