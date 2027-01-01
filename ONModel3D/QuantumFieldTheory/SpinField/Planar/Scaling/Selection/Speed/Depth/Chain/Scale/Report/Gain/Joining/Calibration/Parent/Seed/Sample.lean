module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Actual

/-! The same equilibrium probe fixes the primitive marked column and the
companion unmarked array, with the original price and every translated support. -/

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

theorem sample (ht : Y.Controlled t)
    (hs : Turn.PairedSource sp X z) (he : Experiment.Price.Exact sp X s h hw z β)
    (hI : Turn.Seed.Invariant I) (hi : o.path i₀ t = I.system C L g.geometry.positive.le)
    (ha : ∀ v, Turn.Fixed η v → Turn.Fixed η (X.arc n (curve t) v))
    (hk : Carrier.Tier.Respects β K) (hp₀ : ∀ g a, p₀.mass (β g a) = p₀.mass a)
    (hu : Strong β θ (s.input b)) (hz : Strong β θ Z)
    (hr : Rows S (along J) (fun _ => U) (fun _ => W) K₁ K₂ t)
    (hsmall : Precision.Seed.Small A (Start.factor o.base.bound (θ.val-η.val)) (max 1 Y.costBound) α t) :
    Affine.Uniform β η (Precision.Circuit.seed E) ∧
      ∀ l, Affine.Background η q (A₀ l) := by
  obtain ⟨hv,hx⟩ := panel_sector sp Y ht i₀ hs hI hi ha
  have hj := actual sp X z hc G hs he hv hk hp₀ hu
  have hv₀ : ∀ x, V x = V 0 := fun x => hv.1 x 0
  have hu₀ : ∀ k a, Turn.Paired θ k (U a) (U (β k a)) :=
    fun k a => pushed g.protect g.small ℓ (Affine.rotate_letter hu k a)
  have hz₀ : ∀ k a, Turn.Paired θ k (W a) (W (β k a)) :=
    fun k a => pushed g.protect g.small ℓ (Affine.rotate_letter hz k a)
  rw [← o.bound i₀ t,hi] at hsmall
  exact ⟨initial hv₀ hj hu₀ hz₀ hI (Precision.Seed.Bare.Rooted.reserve θ B C L)
    hr hsmall (Y.branch.input_le ht.1.disk full (i₀,none)),hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
