module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Labels

/-! Use the support of the stopped array to evaluate every finite layer on the physical child region. -/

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

open Precision.Circuit (Supported restrict_layer labels)

variable {F₀ c W N}

theorem Prefix.restricted (h : F₀.Prefix c W N t) (U : ℕ → Finset Site)
    (hs : ∀ j ≤ N, Supported q (U j) (Y j)) :
    ∀ l < N, ∀ X, Bundle.view X₀.F u r (q^2) X (Y (l+1)) =
      ∑ e : ↥(choices m H (labels H (U l)) X),
        selected g η q (Bundle.prepare X₀ r n curve t (Y l)) e := by
  intro l hl X
  refine restrict_layer g η ?_ ?_ (h.layer l hl) X
  · rw [Bundle.prepare,Bundle.duplicate_apply]
    exact hs l hl.le
  intro i
  rw [Bundle.prepare,Bundle.duplicate_apply]
  change (Y l).1 i = 0 → X₀.arc n (curve t) ((Y l).1 i) = 0
  intro hi
  rw [hi,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel
end
