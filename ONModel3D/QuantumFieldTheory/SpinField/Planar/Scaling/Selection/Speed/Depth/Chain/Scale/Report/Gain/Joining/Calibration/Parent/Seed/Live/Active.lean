module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live.Rules

/-! After funding, restrict only the real parameter. The physical correction remains common to every cofinal depth and every final radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live

open Filter Network Network.Flow Acceleration
open Precision.Circuit (stage corrected boxes)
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
    {Z : ℝ → A → Mass X.F u} (G : Grading X.F m) (i₀ : Inputs o)

local notation "Q₀" => Precision.Chart.Child.word ℓ G h.upper h.fit.one θ (s.input b)
local notation "J" => letterColumn X z (rule hc 0) p₀ Q₀
local notation "U" => (fun c => Precision.Seed.Shrink.push ℓ g.small g.protect θ (s.input b c))
local notation "W" => (fun c => Precision.Seed.Shrink.push ℓ g.small g.protect θ (Z t c))
local notation "S" => Euclidean.source X z g
local notation "A₀" => (‖X.m.lift n‖ + 1)


variable {G₀ ε J₀ t₀ : ℝ} (l : Length X.F u (scale X.F ℓ).val δ)
    (b₀ : Buffer X.F m u (Length.width X.F δ) t₀)
    (pad : A) (cap : Experiment.Capacity hc J₀ ε G₀)

local notation "A₁" => Precision.Circuit.bound X.F η r K₃ (Precision.Circuit.allowance l η A J₀) A₀ a m
local notation "V" => (fun t => reprice (F := X.F) (le_refl u) hw ∘ Z t)

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096

def Active (I : Rooted X.F (r*(1/2+δ)) r H η θ B) (K₁ K₂ K₃ : ℝ)
    (p₀ : Law A) (β : Group3 →* Equiv.Perm A)
    (u₀ : A → Mass X.F u) (t : ℝ) : Prop :=
  let v := reprice (le_refl u) hw ∘ u₀
  SmallAt Y l K₃ t₀ ε t ∧
  (∀ n w, Turn.Fixed η w → Turn.Fixed η (X.arc n (curve t) w)) ∧
  Strong β θ u₀ ∧ Strong β η v ∧
  (∑ a, v a = Letter.Period.Magnetic.Report.vacuum X.F u η) ∧
  Precision.Activity.size v ≤ K₃ ∧
  ∃ y : Solution b₀ X.h (X.F.put X.o η.width (curve t)) v hc J₀
    (fraction l η * R₀), Selected β y ∧ Continuous y.output ∧
    Rules Y G i₀ l y pad cap I K₁ K₂ p₀ β

variable {ι : Type*} {l₀ : Filter ι} {w₀ : ι → ℝ}

theorem active {w : Lag.Collar X.F u r (r*δ/10) a}
    (hd : BlockDepth X w M m n C P D)
    (hbudget : Cluster.Budget (Register.constant m H) A₁ (R₀/4) q)
    (hbase : curve 0 = X.base) (ha : AnalyticAt ℝ curve 0) (he : Turn.Equivariant sp X z β)
    (hI : Turn.Seed.Invariant I) (hi : ∀ t, o.path i₀ t = I.system C L g.geometry.positive.le)
    (hk : Carrier.Tier.Respects β K) (hp₀ : ∀ g a, p₀.mass (β g a) = p₀.mass a)
    (hu : Strong β θ (s.input b))
    (hr : ∀ᶠ t in 𝓝 (0:ℝ), Rows S (along J) (fun _ => U)
      (fun _ => fun c => Precision.Seed.Shrink.push ℓ g.small g.protect θ (Z t c)) K₁ K₂ t)
    (ht₀ : 0 ≤ t₀) (ht₁ : t₀ < 1/2)
    (hK : Carrier.Spin.Central m (Gap.Local.border m t₀) (rule hc))
    (hz : Tendsto w₀ l₀ (𝓝[≠] 0))
    (hread : ∀ᶠ i in l₀, let t := w₀ i
      (∀ n w, Turn.Fixed η w → Turn.Fixed η (X.arc n (curve t) w)) ∧
      Strong β θ (Z t) ∧ Strong β η (V t) ∧
      (∑ a, V t a = Letter.Period.Magnetic.Report.vacuum X.F u η) ∧
      Precision.Activity.size (V t) ≤ K₃ ∧
      ∃ y : Solution b₀ X.h (X.F.put X.o η.width (curve t)) (V t) hc J₀
        (fraction l η * R₀), Selected β y ∧ Continuous y.output) :
    ∀ᶠ i in l₀, Active Y G i₀ l b₀ pad cap I K₁ K₂ K₃ p₀ β (Z (w₀ i)) (w₀ i) := by
  have hlim := hz.mono_right nhdsWithin_le_nhds
  filter_upwards [hread,hlim.eventually hr,
    hlim.eventually (Precision.Circuit.Panel.near Y l hbase ha K₃ t₀ cap.positive)] with i hv hr' hs
  obtain ⟨hf,hz',hv',h₀,hZ,y,hsel,hy⟩ := hv
  refine ⟨hs,hf,hz',hv',h₀,hZ,y,hsel,hy,?_⟩
  exact rules Y G i₀ l y pad cap hd hbudget hZ hs hbase ha hy he hI (hi _) (hf n) hk hp₀
    hu hz' hr' hsel ht₀ ht₁ hK

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live
end
