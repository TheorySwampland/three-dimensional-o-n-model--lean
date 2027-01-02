module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Cone.Coordinate

/-! The same clipped chart, with one fixed correction and arbitrary finite top radii, has the homogeneous limiting entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs BlockDepth)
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
set_option maxHeartbeats 1400000

open Acceleration (stop full)
open Turn.Draw.Local (Panel)
open Precision.Seed (Rows Small along)
open Precision.Seed.Bare (Rooted)
open Acceleration.Support (Space)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)

variable (Y : Panel X₀ z g o hp curve M P D) (c : Inputs o)
    {K K₁ K₂ t Λ : ℝ} (I : Rooted X₀.F (r*(1/2+δ)) r H η θ K)
    (J : A → low Q Δ p →L[ℝ] Space X₀.F (r/2) r {0})
    (U W : A → Space X₀.F (r/2) r {0})

local notation "S₀" => Euclidean.source X₀ z g
local notation "L₀" => Precision.Seed.allowance θ (K₁+K₂)
local notation "B₀" => Start.factor o.base.bound (θ.val-η.val)
local notation "Z₀" => Precision.Seed.budget A B₀ (max 1 Y.costBound)
local notation "ρ₀" => (((width m:ℝ)^M)⁻¹)
local notation "F₀" => I.entries C L₀ S₀ J U W t
local notation "V₀" => (fun N k => Y.vector (stop N) t (c,some (boxes m N k 0)))
local notation "X₁" => (fun N k i => Bundle.prepare X₀ r n curve t
  (Y.array (stop N) t (c,some (boxes m N k 0)) i))
local notation "E₀" => (fun N k i => labels H (boxes m N k i))
local notation "M₀" => (fun N k i => boxes m N k (i+1))
open Letter.Period.Magnetic.Report (zone)
open Calibration
open Parent (Length Entries)
open Gap.Broad (Buffer Solution)
open Slot (Mass)
variable {γ t₀ J₀ K₃ G ε : ℝ} (l : Length X₀.F u r δ)
    {h₀ : Slot.Room X₀.F u η γ} {O : X₀.F.Tables} {Z : A → Mass X₀.F u}
    {K₀ : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K₀}
    {b₀ : Buffer X₀.F m u (Length.width X₀.F δ) t₀}
    (y : Gap.Broad.Solution b₀ h₀ O Z hc J₀ (Parent.fraction l η * (((width m:ℝ)^M)⁻¹)))
    (p₀ : Law A) (pad : A) (cap : Experiment.Capacity hc J₀ ε G)

local notation "A₀" => (‖X₀.m.lift n‖ + 1)
local notation "A₁" => bound X₀.F η r K₃ (Circuit.allowance l η A J₀) A₀ a m
local notation "D₀" => Parent.ceiling X₀.F η r (zone m t₀) K₃ a
local notation "W₀" => Fast.charge Z₀ D₀ (A₀*Y.costBound) ρ₀
local notation "d₀" => (fun N k => stage g l y p₀ pad cap q (F₀ (V₀ N k)) (X₁ N k)
  (E₀ N k) (M₀ N k) N)

variable {w : Lag.Collar X₀.F u r (r*δ/10) a}
    (hd : BlockDepth X₀ w M m n C P D)
    (hbudget : Cluster.Budget (Register.constant m H)
      (bound X₀.F η r K₃ (Circuit.allowance l η A J₀) (‖X₀.m.lift n‖ + 1) a m) ((((width m:ℝ)^M)⁻¹)/4) q)
    (hZ : Precision.Activity.size Z ≤ K₃)
    (hs : SmallAt Y l K₃ t₀ ε t)
    (hi : o.path c t = I.system C (Precision.Seed.allowance θ (K₁+K₂)) g.geometry.positive.le)
    (hr : Precision.Seed.Rows (Euclidean.source X₀ z g) (along J) (fun _ => U) (fun _ => W) K₁ K₂ t)

local notation "V₁" => Y.vector full t (c,none)
local notation "X₂" => (fun i => Bundle.prepare X₀ r n curve t (Y.array full t (c,none) i))
local notation "v₁" => field g l y p₀ pad cap q (F₀ V₁) X₂

include hs hi hr in
theorem seed_limit (hbase : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (K' : ℕ → ℕ) (X : Finset Site) (hx : Connected H X) :
    Tendsto (fun N => F₀ (V₀ N (K' N)) X hx) atTop (𝓝 (F₀ V₁ X hx)) := by
  have ht := hs.2.1
  rw [← o.bound c t,hi] at ht
  exact rooted_limit I S₀ hr ht
    (Y.vector_limit c K' hbase ha (hs.1 c ∅ 0).control.1.disk)
    (.of_forall fun N => (hs.1 c (boxes m N (K' N) 0) N).solve.1) X hx

include hd hbudget hZ hs hi hr in
theorem convergence (hbase : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (hy : Continuous y.output) (K' : ℕ → ℕ) :
    (∀ N i, Safe l h₀ m ε (d₀ N (K' N) i)) ∧ (∀ i, Safe l h₀ m ε (v₁ i)) ∧
    (∀ i, Precision.Activity.size (Parent.normalize l h₀ ∘ Parent.cell (v₁ i) 0) ≤ ε * ρ₀^i) ∧
    ∀ i, Tendsto (fun N => d₀ N (K' N) i) atTop (𝓝 (v₁ i)) := by
  have hw : 2 ≤ (width m:ℝ) := by linarith only [g.geometry.broad]
  have hh := Register.width_real m
  exact closed g l y p₀ pad cap q (F₀ V₁) X₂
    (n := id) (R₀ := fun N => boxes m N (K' N))
    (base' := fun N => F₀ (V₀ N (K' N))) (xs' := fun N => X₁ N (K' N))
    tendsto_id (boxes_deep K' hw tendsto_id) hy
    (seed_limit Y c I J U W l hs hi hr hbase ha K')
    (Y.coordinates c K' hbase ha (hs.1 c ∅ 0).control.1.disk)
    (by positivity : 0 < ρ₀)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_two.trans hw)))
    (mul_nonneg (price_nonneg Y K₃ t₀) (norm_nonneg _)) hs.2.2.2.2
    (fun N => on_box Y c I J U W l y p₀ pad cap hd hbudget hZ hs hi hr N (K' N))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel
end
