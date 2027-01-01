module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Catalogue

/-! A fixed output support has finitely many inverse choices. The product estimates therefore give its full order on every stopped physical atlas. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order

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

open Turn.Draw.Local (Panel)
open Turn.Draw (choices Covers)
variable (F₀ : Panel X₀ z g o hp curve M P D) (c : Inputs o)
    (W : Finset Site) (N : ℕ)

local notation "v₀" => (fun t => F₀.vector (stop N) t (c,some W))
local notation "Y" => (fun t => F₀.array (stop N) t (c,some W))

theorem prefix_order (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (j : ℕ) (hj : j ≤ N) (X : Finset Site) :
    AtLeast X.card (fun t => Bundle.view X₀.F u r (q^2) X (Y t j)) := by
  have h := (F₀.prefixes h₀ ha).mono fun _ ht => ht c W N
  induction j generalizing X with
  | zero =>
    by_cases hx : Connected H X
    · by_cases hW : X ⊆ W
      · exact initial F₀ c W N h X hx hW
      by_cases he : X.card = 1
      · rw [he]
        exact (activity_order F₀ c W N h 0).linear _
      exact AtLeast.zero (h.mono fun _ ht => ht.outside X he hW)
    exact AtLeast.zero (h.mono fun _ ht => ht.absent _ hj _ hx)
  | succ j ih =>
    by_cases hx : Connected H X
    · let S := Precision.Circuit.catalogue m H X
      have hS : Covers m H X S := Precision.Circuit.covers m g.geometry.positive.le X
      have hh (X) := ih (Nat.le_of_succ_le hj) X
      have hy := prepared_order F₀ c W N h h₀ ha j
      have he (X : Finset Site) : AtLeast X.card
          (fun t => Bundle.view X₀.F u r (q^2) X (Bundle.prepare X₀ r n curve t (Y t j)).1) :=
        (hh X).congr <| Eventually.of_forall fun _ => by rw [Bundle.prepare,Bundle.duplicate_apply]
      refine (AtLeast.sum (fun i : ↥(choices m H S X) => selected_order g η q hy he i)).congr ?_
      exact h.mono fun _ ht => congrArg norm (ht.layer j hj X S hS hx.1).symm
    exact AtLeast.zero (h.mono fun _ ht => ht.absent _ hj _ hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
