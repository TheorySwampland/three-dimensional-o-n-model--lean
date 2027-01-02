module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel.Install
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Observation

/-! Use a single physical correction for every stopping sequence. Its finite rules read the exact clipped stages on the actual nested boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live

open Filter Network Network.Flow Acceleration
open Precision.Circuit (corrected boxes)
open Precision.Circuit.Panel (SmallAt)
open Network.Eliminate (low)
open Slot (Mass scale)
open High (Supply)
open Gap.Broad (Buffer Solution)
open Gap.Broad.Exchange (Selected)
open Acceleration.Menu (Column Signal)
open Acceleration.Euclidean (Program Inputs BlockDepth)
open Precision.Seed (along Rows)
open Precision.Seed.Bare (Rooted)
open Precision.Seed.Bare.Rooted (letterColumn)
open Turn.Draw.Local (Panel)
open UniqueCFT.Report (Law)
open Recovery.Letter.Restart.Symmetry (Group3)
open Symmetry.Spatial (Strong)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Report (Grading)
open Letter.Period.Magnetic.Recovery (reprice)
open Meet.Terminal (rule)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {sp : Spectrum Q Δ} {X : Supply κ Q Δ p d u η}
    {M a n m j i b k ℓ : ℕ} {H δ C σ T P D B K₁ K₂ K₃ q t : ℝ}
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
local notation "L" => Precision.Seed.allowance θ (K₁+K₂)
local notation "R₀" => (((width m:ℝ)^M)⁻¹)

variable {I : Rooted X.F ((scale X.F ℓ).val*(1/2+δ)) (scale X.F ℓ).val H η θ B}
    {Z : A → Mass X.F u} (G : Grading X.F m) (i₀ : Inputs o)

local notation "Q₀" => Precision.Chart.Child.word ℓ G h.upper h.fit.one θ (s.input b)
local notation "J" => letterColumn X z (rule hc 0) p₀ Q₀
local notation "U" => (fun c => Precision.Seed.Shrink.push ℓ g.small g.protect θ (s.input b c))
local notation "W" => (fun c => Precision.Seed.Shrink.push ℓ g.small g.protect θ (Z c))
local notation "S" => Euclidean.source X z g
local notation "A₀" => (‖X.m.lift n‖ + 1)

variable {G₀ ε J₀ t₀ : ℝ} (l : Length X.F u (scale X.F ℓ).val δ)
    {b₀ : Buffer X.F m u (Length.width X.F δ) t₀}
    (y : Gap.Broad.Solution b₀ X.h (X.F.put X.o η.width (curve t)) (reprice (le_refl u) hw ∘ Z) hc J₀
      (Parent.fraction l η * (((width m:ℝ)^M)⁻¹)))
    (pad : A) (cap : Experiment.Capacity hc J₀ ε G₀)

local notation "A₁" => Precision.Circuit.bound X.F η r K₃ (Precision.Circuit.allowance l η A J₀) A₀ a m

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

def Rules (I : Rooted X.F (r*(1/2+δ)) r H η θ B) (K₁ K₂ : ℝ)
    (p₀ : Law A) (β : Group3 →* Equiv.Perm A) : Prop :=
  ∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ R : ℕ,
    let L₁ := Precision.Seed.allowance θ (K₁+K₂)
    let col := letterColumn X z (rule hc 0) p₀ Q₀
    let base := fun j => I.entries C L₁ S col U W t
      (Y.vector (stop (N j)) t (i₀,some (boxes m (N j) R 0)))
    let xs := fun j i => Bundle.prepare X r n curve t
      (Y.array (stop (N j)) t (i₀,some (boxes m (N j) R 0)) i)
    let E₁ := fun j i => Precision.Circuit.labels H (boxes m (N j) R i)
    let M₁ := fun j i => boxes m (N j) R (i+1)
    let rows := fun j => Precision.Circuit.stage g l y p₀ pad cap q (base j) (xs j) (E₁ j) (M₁ j) (N j)
    ∃ e : Experiment.Installed cap y.edit p₀ β M (atTop : Filter ℕ),
      ∀ j i z, e.rules j i z = corrected l y p₀ (rows j i) cap z

theorem rules {w : Lag.Collar X.F u r (r*δ/10) a}
    (hd : BlockDepth X w M m n C P D)
    (hbudget : Cluster.Budget (Register.constant m H) A₁ (R₀/4) q)
    (hZ : Precision.Activity.size (reprice (le_refl u) hw ∘ Z) ≤ K₃)
    (hs : SmallAt Y l K₃ t₀ ε t)
    (hbase : curve 0 = X.base) (ha : AnalyticAt ℝ curve 0)
    (hy : Continuous y.output) (he : Turn.Equivariant sp X z β)
    (hI : Turn.Seed.Invariant I) (hi : o.path i₀ t = I.system C L g.geometry.positive.le)
    (hf : ∀ v, Turn.Fixed η v → Turn.Fixed η (X.arc n (curve t) v))
    (hk : Carrier.Tier.Respects β K) (hp₀ : ∀ g a, p₀.mass (β g a) = p₀.mass a)
    (hu : Strong β θ (s.input b)) (hz : Strong β θ Z)
    (hr : Rows S (along J) (fun _ => U) (fun _ => W) K₁ K₂ t)
    (hsel : Selected β y) (ht₀ : 0 ≤ t₀) (ht₁ : t₀ < 1/2)
    (hK : Carrier.Spin.Central m (Gap.Local.border m t₀) (rule hc)) :
    Rules Y G i₀ l y pad cap I K₁ K₂ p₀ β := by
  intro N hn R
  exact Precision.Circuit.Panel.installed sp Y G i₀ l y pad cap R hd hbudget hZ hs hbase ha
    hy hn he.paired he.exact hI hi hf hk hp₀ hu hz hr hsel ht₀ ht₁ hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live
end
