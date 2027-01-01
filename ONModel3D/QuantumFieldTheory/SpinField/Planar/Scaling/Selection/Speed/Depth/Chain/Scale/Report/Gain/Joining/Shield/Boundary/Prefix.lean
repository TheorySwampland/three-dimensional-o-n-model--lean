module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Order.Within

/-! Read the clipped nonlinear seed inside its region and keep the same finite cone for each subsequent output. -/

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

structure Prefix (t : ℝ) : Prop where
  control : F₀.Controlled t
  initial : ∀ X (hX : Connected H X), X ⊆ W →
    Bundle.view X₀.F u r (q^2) X (F₀.array (stop N) t (c,some W) 0) =
      Bundle.extend X₀.F r g.room X
        ((((o.path c t).insertion X hX).recipe (source X₀ z g)).series.sum
          (t,F₀.vector (stop N) t (c,some W)))
  outside : ∀ X : Finset Site, X.card ≠ 1 → ¬ X ⊆ W →
    Bundle.view X₀.F u r (q^2) X (F₀.array (stop N) t (c,some W) 0) = 0
  absent : ∀ l ≤ N, ∀ X, ¬ Connected H X →
    Bundle.view X₀.F u r (q^2) X (F₀.array (stop N) t (c,some W) l) = 0
  layer : ∀ l < N, ∀ X S, Covers m H X S → X.Nonempty →
    Bundle.view X₀.F u r (q^2) X (F₀.array (stop N) t (c,some W) (l+1)) =
      ∑ e : ↥(choices m H S X), selected g η q
        (Bundle.prepare X₀ r n curve t (F₀.array (stop N) t (c,some W) l)) e

variable {F₀ c W N}

theorem Prefix.solve (h : F₀.Prefix c W N t) :
    ‖v₀‖ ≤ F₀.costBound * ‖t‖ ∧
    ∀ l, ‖Y l‖ ≤ F₀.costBound * ‖t‖ * rate (X₀.F.ratio.val^(a+n)) D d^l :=
  ⟨F₀.branch.input_le h.control.1.disk _ _,F₀.branch.activity_le h.control.1.disk _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel
end
