module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Order.Stopped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Finite

/-! A stopped trial uses the same source and every packet
identity up through the terminal level, with zero terminal
low projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Acceleration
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

open scoped NNReal

variable (c : Inputs o) (N : ℕ)
local notation "v₀" => (F₀.vector (stop N) t c)
local notation "Y" => (F₀.array (stop N) t c)

structure Prefix (t : ℝ) : Prop where
  control : F₀.Controlled t
  initial : ∀ X (hX : Connected H X), Bundle.view X₀.F u r (q^2) X (F₀.array (stop N) t c 0) =
    Bundle.extend X₀.F r g.room X
      ((((o.path c t).insertion X hX).recipe (source X₀ z g)).series.sum (t,F₀.vector (stop N) t c))
  absent : ∀ l ≤ N, ∀ X, ¬ Connected H X → Bundle.view X₀.F u r (q^2) X (F₀.array (stop N) t c l) = 0
  layer : ∀ l < N, ∀ X S, Draw.Covers m H X S → X.Nonempty →
    Bundle.view X₀.F u r (q^2) X (F₀.array (stop N) t c (l+1)) =
      ∑ i : ↥(choices m H S X),
        Draw.selected g η q (Bundle.prepare X₀ r n curve t (F₀.array (stop N) t c l)) i

variable {F₀ c N}

theorem Prefix.solve (h : F₀.Prefix c N t) :
    ‖v₀‖ ≤ F₀.costBound * ‖t‖ ∧
    (∀ l, ‖Y l‖ ≤ F₀.costBound * ‖t‖ * rate (B^(a+n)) D d^l) ∧
    (∀ x w, 1/2 ≤ tilt X₀ z v₀ x w) ∧
    Y 0 = (seed X₀ z g (o.path c t) hp.one).series.run t v₀ ∧
    (∀ j < N, Y (j+1) = Draw.advance X₀ g hp curve t (Y j)) ∧
    F₀.operator.Q N (Y N) = 0 :=
  ⟨F₀.branch.input_le h.control.1.disk _ _,F₀.branch.activity_le h.control.1.disk _ _,
    h.control.2 _ _,F₀.stopped h.control _ _⟩

theorem Prefix.flat (h : F₀.Prefix c N t) (hc : (o.path c t).Covariant) :
    (∀ x, v₀ x = v₀ 0) ∧ (∀ x w, tilt X₀ z v₀ x w = tilt X₀ z v₀ 0 w) ∧
    ∀ l, Y l ∈ Bundle.homogeneous X₀.F u r (q^2) := by
  obtain ⟨hv,hy⟩ := F₀.homogeneous h.control c hc (stop N)
  exact ⟨fun x => hv x 0,F₀.tilt_eq h.control c hc (stop N),hy⟩

end Atlas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
