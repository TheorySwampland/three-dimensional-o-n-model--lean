module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Budget

/-! The charged live part of every installed transition meets the same envelope, including the center parameter zero. -/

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

variable {w : Lag.Collar X₀.F u r (r*δ/10) a}
    (hd : BlockDepth X₀ w M m n C P D)
    (hbudget : Cluster.Budget (Register.constant m H)
      (bound X₀.F η r K₃ (Circuit.allowance l η A J₀) (‖X₀.m.lift n‖ + 1) a m) ((((width m:ℝ)^M)⁻¹)/4) q)
    (hZ : Precision.Activity.size Z ≤ K₃)
    (hs : SmallAt Y l K₃ t₀ ε t)
    (hi : o.path c t = I.system C (Precision.Seed.allowance θ (K₁+K₂)) g.geometry.positive.le)
    (hr : Precision.Seed.Rows (Euclidean.source X₀ z g) (along J) (fun _ => U) (fun _ => W) K₁ K₂ t)


open Turn
open Meet.Terminal (rule)
open Recovery.Letter (Word)
open Transmit (target)
open Roster (Words)
open Regroup (options)
open Raise (Touched)
open Real (exp)
open Arrival (reserve active amount)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (envelope)

variable {L q₁ k₁ : ℝ} {B X Z' : Finset Site} {p' : Draw.Marked}
local notation "c₀" => Circuit.allowance l η A J₀

include hd hbudget hZ hs hi hr in
theorem arrival (hL : 0 < L) (hl : reserve k₁ c₀ W₀ * ‖t‖ ≤ L)
    (hq₁ : 0 < q₁) (hk : 0 ≤ k₁) (hq : exp k₁ * q₁ ≤ q)
    (N R : ℕ) {ℓ : ℕ} (hℓ : ℓ < N)
    {P' : Site → Word A m → Law A}
    (he : ∀ z, P' z = corrected l y p₀ (d₀ N R ℓ) cap z)
    (hI : X ⊆ target m B p') (hp' : Register.Packet H p'.1) (hS : p'.1 ⊆ E₀ N R ℓ)
    (x : ∀ v : ↥(options m (boxes m N R (ℓ+1) \ B) p'),
      Touched A (Arrival.active hp' v) → Words A (Prune.place (zone m t₀) Z' X p' v)) :
    (∑ v, ∑ a, ∑ z, |Prune.scalar v pad P' (rule hc 0) (envelope m M q₁ L ℓ)
      (zone m t₀) (x v a) z| * Arrival.amount (d₀ N R ℓ) (Arrival.active hp' v) a) ≤
      exp (-k₁ * (Register.size p'.1:ℝ)) := by
  have hw : 1 ≤ (width m:ℝ) := by linarith only [g.geometry.broad]
  have ha := on_box Y c I J U W l y p₀ pad cap hd hbudget hZ hs hi hr N R
  have ht := stage_safe g l y p₀ pad cap q _ _
    (by positivity : 0 < R₀) (inv_le_one_of_one_le₀ (one_le_pow₀ hw))
    (mul_nonneg (price_nonneg Y K₃ t₀) (norm_nonneg _)) hs.2.2.2.2 ha ℓ
  have ho : ∀ z, {z} ∉ E₀ N R ℓ → d₀ N R ℓ {z} = 0 :=
    fun _ hz => stage_off g l y p₀ pad cap q _ _ ℓ hz
  rw [funext he]
  exact Prune.controlled pad (d₀ N R ℓ) hI hp' l y p₀ cap (ha ℓ hℓ.le)
    (price_nonneg Y K₃ t₀) hL hl hq₁ hk hq hS ht ho x

open Translation.Packet (packets mem_packets)

include hd hbudget hZ hs hi hr in
theorem covered (hL : 0 < L) (hl : reserve k₁ c₀ W₀ * ‖t‖ ≤ L)
    (hq₁ : 0 < q₁) (hk : 0 ≤ k₁) (hq : exp k₁ * q₁ ≤ q)
    (N R : ℕ) {ℓ : ℕ} (hℓ : ℓ < N)
    {P' : Site → Word A m → Law A}
    (he : ∀ z, P' z = corrected l y p₀ (d₀ N R ℓ) cap z)
    (hI : X ⊆ target m B p') {B' : Finset Site}
    (hp' : p'.1 ∈ packets H (Board.available H (boxes m N R ℓ) B')) :
    Prune.Covered (A := boxes m N R (ℓ+1)) (M := B) hp' (d₀ N R ℓ) pad P' (rule hc 0)
      (envelope m M q₁ L ℓ) k₁ (zone m t₀) Z' X :=
  arrival Y c I J U W l y p₀ pad cap hd hbudget hZ hs hi hr hL hl hq₁ hk hq
    N R hℓ he hI (mem_packets.mp hp').2
    (fun _ hx => (Finset.mem_filter.mp ((mem_packets.mp hp').1 hx)).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel
end
