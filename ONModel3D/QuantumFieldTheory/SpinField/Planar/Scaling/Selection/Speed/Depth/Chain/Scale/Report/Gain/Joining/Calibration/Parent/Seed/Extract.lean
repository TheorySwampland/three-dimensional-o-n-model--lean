module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Letter

/-! Install the calibrated process for the physical seed. Every finite layer
and the limiting process use the repriced version of the same stationary letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed

open Network Network.Flow Acceleration
open Network.Eliminate (low)
open Acceleration.Support (Space)
open Slot (Mass scale)
open High (Supply)
open Acceleration.Menu (Column Signal)
open Acceleration.Euclidean (Program Inputs)
open Precision.Seed (Rows along allowance)
open Precision.Seed.Bare (Rooted)
open Precision.Seed.Bare.Rooted (letterColumn)
open Turn.Draw.Local (Panel)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Symmetry.Spatial (Strong)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Report (Grading)
open Meet.Terminal (rule)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (sp : Spectrum Q Δ) {X : Supply κ Q Δ p d u η}
    {M a n m j i b k ℓ : ℕ} {H δ C σ T P D B K₁ K₂ α q t : ℝ}
    {A : Type} [Fintype A] {s : Signal A X.F u Δ σ}
    {h : Slot.Room X.F u θ (X.F.ratio.val^3)} {hw : η.val ≤ θ.val}
    {z : Column X s h hw (scale X.F ℓ).val m j i b k C T}
    {g : Cluster.Scheme X.F u (scale X.F ℓ).val H δ m a}
    {hp : Cluster.Paid X.F η a m H ((X.F.ratio.val^(a+n))^(3-d)) q}
    {o : Program X.F (scale X.F ℓ).val H δ η θ C}
    {curve : ℝ → Table.Map X.F.Tone} (Y : Panel X z g o hp curve M P D)
    {β : Group3 →* Equiv.Perm A} {K : Reference.Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {p₀ : Law A}

local notation "r" => Subtype.val (scale X.F ℓ)
local notation "L" => allowance θ (K₁+K₂)

variable {I : Rooted X.F ((scale X.F ℓ).val*(1/2+δ)) (scale X.F ℓ).val H η θ B}
    {Z : A → Mass X.F u} (G : Grading X.F m) (i₀ : Inputs o)

local notation "Q₀" => Precision.Chart.Child.word ℓ G h.upper h.fit.one θ (s.input b)
local notation "J" => letterColumn X z (rule hc 0) p₀ Q₀
local notation "U" => (fun c => Precision.Seed.Shrink.push ℓ g.small g.protect θ (s.input b c))
local notation "W" => (fun c => Precision.Seed.Shrink.push ℓ g.small g.protect θ (Z c))
local notation "V" => Y.vector full t (i₀,none)
local notation "S" => Euclidean.source X z g
local notation "E" => I.entries C L S J U W t V
local notation "A₀" => (fun l => Bundle.duplicate X.F u r (X.arc n (curve t)) (Y.array full t (i₀,none) l))

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1000000

open Gap.Broad (Buffer Solution)
open Gap.Broad.Exchange (Selected)
open Precision.Circuit (Source Safe)
open Precision.Activity (size)
open Letter.Period.Magnetic.Recovery (reprice)
open Filter
open scoped Topology

variable {G₀ ε J₀ C₀ t₀ γ : ℝ}
    (l : Length X.F u (scale X.F ℓ).val δ)
    {b₀ : Buffer X.F m u (Length.width X.F δ) t₀}
    {f : Slot.Room X.F u η γ} {O : X.F.Tables}
    (y : Solution b₀ f O (reprice (le_refl u) hw ∘ Z) hc J₀ C₀)
    (pad : A) (cap : Experiment.Capacity hc J₀ ε G₀)
    (base : ℕ → Source A X.F ((scale X.F ℓ).val*(1/2+δ)) (scale X.F ℓ).val H)
    (xs : ℕ → ℕ → Bundle.Pair X.F u (scale X.F ℓ).val)
    (F₀ : ℕ → ℕ → Finset (Finset Site)) (M₀ : ℕ → ℕ → Finset Site) (N : ℕ → ℕ)

local notation "d₁" => (fun j => Precision.Circuit.stage g l y p₀ pad cap q (base j) (xs j) (F₀ j) (M₀ j) (N j))
local notation "v₁" => Precision.Circuit.field g l y p₀ pad cap q E A₀

def extract (ht : Y.Controlled t)
    (hs : Turn.PairedSource sp X z) (he : Experiment.Price.Exact sp X s h hw z β)
    (hI : Turn.Seed.Invariant I) (hi : o.path i₀ t = I.system C L g.geometry.positive.le)
    (ha : ∀ v, Turn.Fixed η v → Turn.Fixed η (X.arc n (curve t) v))
    (hk : Carrier.Tier.Respects β K) (hp₀ : ∀ g a, p₀.mass (β g a) = p₀.mass a)
    (hu : Strong β θ (s.input b)) (hz : Strong β θ Z)
    (hr : Rows S (along J) (fun _ => U) (fun _ => W) K₁ K₂ t)
    (hsmall : Precision.Seed.Small A (Start.factor o.base.bound (θ.val-η.val)) (max 1 Y.costBound) α t)
    (hy : Selected β y) (ht₀ : 0 ≤ t₀) (ht₁ : t₀ < 1/2)
    (hK : Carrier.Spin.Central m (Gap.Local.border m t₀) (rule hc))
    (hd : ∀ j i, Safe l f m ε (d₁ j i))
    (hv : ∀ i, Safe l f m ε (v₁ i))
    (hb : ∀ i, size (normalize l f ∘ cell (v₁ i) 0) ≤ ε * (((width m:ℝ)^M)⁻¹)^i)
    (hw₀ : ∀ i, Tendsto (fun j => d₁ j i) atTop (𝓝 (v₁ i))) :
    Experiment.Installed cap y.edit p₀ β M (atTop : Filter ℕ) := by
  have hv₀ := sample sp Y G i₀ ht hs he hI hi ha hk hp₀ hu hz hr hsmall
  exact install g l y p₀ pad cap q E A₀ (Width.strong hw hz)
    hp₀ hy ht₀ ht₁ hK hk hv₀.2 hv₀.1 hv base xs F₀ M₀ N hd hb hw₀

theorem extract_rules (ht : Y.Controlled t)
    (hs : Turn.PairedSource sp X z) (he : Experiment.Price.Exact sp X s h hw z β)
    (hI : Turn.Seed.Invariant I) (hi : o.path i₀ t = I.system C L g.geometry.positive.le)
    (ha : ∀ v, Turn.Fixed η v → Turn.Fixed η (X.arc n (curve t) v))
    (hk : Carrier.Tier.Respects β K) (hp₀ : ∀ g a, p₀.mass (β g a) = p₀.mass a)
    (hu : Strong β θ (s.input b)) (hz : Strong β θ Z)
    (hr : Rows S (along J) (fun _ => U) (fun _ => W) K₁ K₂ t)
    (hsmall : Precision.Seed.Small A (Start.factor o.base.bound (θ.val-η.val)) (max 1 Y.costBound) α t)
    (hy : Selected β y) (ht₀ : 0 ≤ t₀) (ht₁ : t₀ < 1/2)
    (hK : Carrier.Spin.Central m (Gap.Local.border m t₀) (rule hc))
    (hd : ∀ j i, Safe l f m ε (d₁ j i))
    (hv : ∀ i, Safe l f m ε (v₁ i))
    (hb : ∀ i, size (normalize l f ∘ cell (v₁ i) 0) ≤ ε * (((width m:ℝ)^M)⁻¹)^i)
    (hw₀ : ∀ i, Tendsto (fun j => d₁ j i) atTop (𝓝 (v₁ i))) (j₀ j₁ : ℕ) (z₀ : Site) :
    (extract sp Y G i₀ l y pad cap base xs F₀ M₀ N
      ht hs he hI hi ha hk hp₀ hu hz hr hsmall hy ht₀ ht₁ hK hd hv hb hw₀).rules j₀ j₁ z₀ = Precision.Circuit.corrected l y p₀ (d₁ j₀ j₁) cap z₀ := by
  exact (Precision.Circuit.guard_eq l y p₀ (d₁ j₀ j₁) cap (hd j₀ j₁) z₀).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
