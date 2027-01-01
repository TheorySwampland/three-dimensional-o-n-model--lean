module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Allowance

/-! Choose the mesh weight before the trial and use one physical price for every depth and every top radius. -/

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
local notation "R₀" => (((width m:ℝ)^M)⁻¹)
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
local notation "W₀" => Fast.charge Z₀ D₀ (A₀*Y.costBound) R₀
local notation "d₀" => (fun N k => stage g l y p₀ pad cap q (F₀ (V₀ N k)) (X₁ N k)
  (E₀ N k) (M₀ N k) N)

theorem mesh (X₀ : Supply κ Q Δ p d u η) (m a n M : ℕ) (r H K₃ J₀ : ℝ)
    (l : Length X₀.F u r δ) (A : Type) [Fintype A] :
    ∀ᶠ q : ℝ in atTop, Cluster.Budget (Register.constant m H)
      (bound X₀.F η r K₃ (Circuit.allowance l η A J₀) (‖X₀.m.lift n‖ + 1) a m) ((((width m:ℝ)^M)⁻¹)/4) q ∧
      Count.constant H * Real.exp (2 - Real.log (q^2)) ≤ 1/2 := by
  have hw := Register.width_real m
  exact Fast.threshold m H (bound_one ..) (by positivity)

def SmallAt (l : Length X₀.F u r δ) (K₃ t₀ ε t : ℝ) : Prop :=
  (∀ c W N, Y.Prefix c W N t) ∧
  Precision.Seed.Small A B₀ (max 1 Y.costBound) (Real.log (q^2)) t ∧
  ‖X₀.arc n (curve t)‖ ≤ A₀ ∧
  Fast.charge Z₀ (Parent.ceiling X₀.F η r (zone m t₀) K₃ a) (A₀*Y.costBound) R₀ * ‖t‖ ≤ (q^6)⁻¹ ∧
  l.up.cost η * (Fast.charge Z₀ (Parent.ceiling X₀.F η r (zone m t₀) K₃ a) (A₀*Y.costBound) R₀*‖t‖) ≤ ε

theorem near (hbase : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (K₃ t₀ : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), SmallAt Y l K₃ t₀ ε t := by
  have hu : AnalyticAt ℝ (X₀.arc n) (curve 0) := by rw [hbase]; exact X₀.arc_analytic n
  have ht : Tendsto (fun t => ‖X₀.arc n (curve t)‖) (𝓝 0) (𝓝 ‖X₀.m.lift n‖) := by
    simpa only [hbase,X₀.arc_base,Function.comp_def] using
      (hu.continuousAt.tendsto.comp ha.continuousAt.tendsto).norm
  filter_upwards [Y.prefixes hbase ha,Precision.Seed.small A B₀ (max 1 Y.costBound) (Real.log (q^2)),
    ht.eventually_le_const (lt_add_one _),charge_near (P := Z₀) (L := (Parent.ceiling X₀.F η r (zone m t₀) K₃ a))
      (K := A₀ * Y.costBound) (R := R₀) l η hp.one hε] with t hp hs ht hc
  exact ⟨hp,hs,ht,hc⟩

theorem price_nonneg (K₃ t₀ : ℝ) : 0 ≤ Fast.charge Z₀ (Parent.ceiling X₀.F η r (zone m t₀) K₃ a) (A₀*Y.costBound) R₀ := by
  have hz : 0 ≤ Z₀ := Precision.Seed.budget_nonneg A
    (Start.factor_one o.base.one (sub_pos.mpr o.base.room)) _
  have hw := Register.width_real m
  have ht := Y.cost_pos
  exact Fast.charge_nonneg hz (zero_le_one.trans (Parent.ceiling_one ..))
    (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel
end
