module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel.Price

/-! The actual stopped panel pays for every marked layer at the agreed block exponent. -/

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

include hd hs in
theorem unmarked_price (N k₀ i : ℕ) :
    ‖X₁ N k₀ i‖ ≤ A₀ * Y.costBound * ‖t‖ * R₀^i := by
  have hΛ : 1 ≤ A₀ := le_add_of_nonneg_left (norm_nonneg _)
  have hρ : Acceleration.rate (X₀.F.ratio.val^(a+n)) D d ≤ R₀ := by
    refine hd.budget.fast.le.trans ?_
    rw [hd.width_eq]
    exact inv_anti₀ (pow_pos hd.budget.pos _)
      (pow_le_pow_right₀ hd.budget.large.le (Nat.le_succ _))
  have hb := (hs.1 c (boxes m N k₀ 0) N).solve.2 i
  refine (duplicate_price (X₀.arc n (curve t)) _ hΛ hs.2.2.1 i).trans ?_
  rw [mul_assoc A₀ Y.costBound,mul_assoc A₀ _ (R₀^i)]
  exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hd.budget.rate_pos.le hρ i)
    (mul_nonneg Y.cost_pos.le (norm_nonneg _)))) (zero_le_one.trans hΛ)

include hd hbudget hZ hs hi hr in
theorem on_box (N k₀ i : ℕ) (hi₀ : i ≤ N) :
    Fast.On q (E₀ N k₀ i) (d₀ N k₀ i) (W₀ * ‖t‖ * R₀^i) := by
  have hΛ : 1 ≤ A₀ := le_add_of_nonneg_left (norm_nonneg _)
  have hb := rows Y c I J U W (hs.1 c (boxes m N k₀ 0) N) hi hr hs.2.1 hΛ hs.2.2.1
  have h₀ : 0 ≤ Z₀ := Precision.Seed.budget_nonneg A
    (Start.factor_one o.base.one (sub_pos.mpr o.base.room)) _
  have hw := Register.width_real m
  have hu : 1 ≤ (width m:ℝ) := by linarith only [g.geometry.broad]
  exact charged g l y p₀ pad cap q _ _ hb rfl hZ hbudget h₀
    (mul_nonneg (zero_le_one.trans hΛ) Y.cost_pos.le) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hu)) hs.2.2.2.1 hs.2.2.2.2
    (fun i _ => unmarked_price Y c l hd hs N k₀ i) hi₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel
end
