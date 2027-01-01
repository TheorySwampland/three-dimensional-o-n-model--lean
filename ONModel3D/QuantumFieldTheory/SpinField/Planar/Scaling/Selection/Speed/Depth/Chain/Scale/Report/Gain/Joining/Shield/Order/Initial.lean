module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Window

/-! Use the actual insertion recipe and the uniform input bound on a stopped atlas. -/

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

theorem pair_order (h : ∀ᶠ t in 𝓝 (0:ℝ), F₀.Prefix c W N t) :
    AtLeast 1 (fun t => (t, v₀ t)) := by
  refine ⟨max 1 F₀.costBound,le_trans zero_le_one (le_max_left ..),?_⟩
  filter_upwards [h] with t ht
  rw [Prod.norm_def,pow_one,max_mul_of_nonneg _ _ (norm_nonneg t),one_mul]
  exact max_le_max le_rfl ht.solve.1

theorem initial (h : ∀ᶠ t in 𝓝 (0:ℝ), F₀.Prefix c W N t)
    (X : Finset Site) (hx : Connected H X) (hw : X ⊆ W) :
    AtLeast X.card (fun t => Bundle.view X₀.F u r (q^2) X (Y t 0)) := by
  let J := source X₀ z g
  let I := fun t => (o.path c t).insertion X hx
  let S := fun t => (I t).shell J hx.1
    (Euclidean.source_bound X₀ z g (o.path c t)) (o.path c t).size
  have ho (t : ℝ) := (S t).order
  have hb (t : ℝ) (l : ℕ) : ‖(S t).series l‖ ≤ (Bundle.rate o.base.bound η θ)^l := by
    rw [← o.bound c t]
    exact (S t).bound l
  have hk := (Bundle.rate_pos o.base.one o.base.room).le
  have hs := input_order (fun t => (S t).series) hk ho hb (pair_order F₀ c W N h)
  apply (hs.linear (Bundle.extend X₀.F r g.room X)).congr
  filter_upwards [h] with t ht
  exact congrArg norm (ht.initial X hx hw).symm

theorem activity_order (h : ∀ᶠ t in 𝓝 (0:ℝ), F₀.Prefix c W N t)
    (j : ℕ) : AtLeast 1 (fun t => Y t j) := by
  let ρ := rate (X₀.F.ratio.val^(a+n)) D d^j
  refine ⟨|F₀.costBound * ρ|,abs_nonneg _,?_⟩
  filter_upwards [h] with t ht
  rw [pow_one]
  refine ((ht.solve.2 j).trans_eq (mul_right_comm _ _ ρ)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)

theorem prepared_order (h : ∀ᶠ t in 𝓝 (0:ℝ), F₀.Prefix c W N t)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) (j : ℕ) :
    AtLeast 1 (fun t => Bundle.prepare X₀ r n curve t (Y t j)) :=
  (activity_order F₀ c W N h j).bounded (Bundle.prepare_analytic (r := r) (n := n) X₀ h₀ ha).continuousAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
