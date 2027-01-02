module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live.Active

/-! Use one physical solution and one measurement per support for all stopping depths, preserving the exact installed rule and its fast activity bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel

open Filter Network Network.Flow Acceleration Calibration
open Network.Eliminate (low)
open Slot (Mass scale)
open High (Supply)
open Parent (Length)
open Gap.Broad (Buffer Solution)
open Gap.Broad.Exchange (Selected)
open Acceleration.Menu (Column Signal)
open Acceleration.Euclidean (Program Inputs BlockDepth)
open Precision.Seed (Rows along)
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
    {X : Supply κ Q Δ p d u η}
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

variable {G₀ ε J₀ t₀ γ : ℝ} (l : Length X.F u (scale X.F ℓ).val δ)
    {b₀ : Buffer X.F m u (Length.width X.F δ) t₀}
    (pad : A) (cap : Experiment.Capacity hc J₀ ε G₀)

open Letter.Period.Magnetic
open Exterior (Reading)
open Transmit (Update)
variable {w : Lag.Collar X.F u (scale X.F ℓ).val ((scale X.F ℓ).val*δ/10) a}
    {ρ : ℝ} {gap : High.Supply.Gap ρ Q Δ d} {j₀ : ℕ}
    {sig : High.Interpret.Stamp X.h X.m.a X.o (curve t)}

local notation "Z₀" => (reprice (F := X.F) (le_refl u) hw ∘ Z)
local notation "A₁" => bound X.F η r K₃ (Circuit.allowance l η A J₀) A₀ a m
local notation "o₀" => X.F.put X.o η.width (curve t)
local notation "v₀" => r*(1/2+δ)
local notation "B₀" => Start.factor o.base.bound (θ.val-η.val)
local notation "B₁" => Precision.Seed.budget A B₀ (max 1 Y.costBound)
local notation "D₀" => Parent.ceiling X.F η r (Report.zone m t₀) K₃ a
local notation "W₀" => Fast.charge B₁ D₀ (A₀*Y.costBound) R₀

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem sampled
    (hd : BlockDepth X w M m n C P D)
    (hbudget : Cluster.Budget (Register.constant m H) A₁ (R₀/4) q)
    (hi : o.path i₀ t = I.system C L g.geometry.positive.le)
    (hr : Precision.Seed.Rows S (along J) (fun _ => U) (fun _ => W) K₁ K₂ t)
    (hobs : X.Observed gap j₀ (curve t) sig)
    (ht : 0 ≤ t₀) (ht' : t₀ < 1/2)
    (hK : Carrier.Spin.Central m (Gap.Local.border m t₀) (rule hc))
    (hstat : Ordinary.Stationary X.h b₀.b Z₀ pad (rule hc 0) o₀)
    (hact : Parent.Seed.Live.Active Y G i₀ l b₀ pad cap I K₁ K₂ K₃ p₀ β Z t) :
    ∃ y : Gap.Broad.Solution b₀ X.h o₀ Z₀ hc J₀ (Parent.fraction l η * R₀),
      Selected β y ∧ Continuous y.output ∧
      ∃ T : Reader X.F (v₀) r, (∀ X, Reading η o₀ Placement.empty (T X)) ∧
      ∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ R : ℕ,
        let boxes₀ := fun j => boxes m (N j) R
        let base := fun j => I.entries C L S J U W t
          (Y.vector (stop (N j)) t (i₀,some (boxes₀ j 0)))
        let xs := fun j i => Bundle.prepare X r n curve t
          (Y.array (stop (N j)) t (i₀,some (boxes₀ j 0)) i)
        let E := fun j i => labels H (boxes₀ j i)
        let M₁ := fun j i => boxes₀ j (i+1)
        let d₁ := fun j => stage g l y p₀ pad cap q (base j) (xs j) (E j) (M₁ j) (N j)
        ∃ e : Experiment.Installed cap y.edit p₀ β M (atTop : Filter ℕ),
          (∀ j i z, e.rules j i z = corrected l y p₀ (d₁ j i) cap z) ∧
          (∀ j i, i ≤ N j → Fast.On q (E j i) (d₁ j i) (W₀*‖t‖*R₀^i)) ∧
          ∀ j i, i < N j →
            Update g l X.h b₀.b (d₁ j i) (d₁ j (i+1)) Z₀ pad (e.rules j i) (rule hc 0)
              (boxes₀ j i) (M₁ j i) (T (boxes₀ j i)) (T (M₁ j i)) (o := o₀) := by
  obtain ⟨hs,_,_,_,hu,hZ,y,hsel,hy,hfirst⟩ := hact
  obtain ⟨T,hT,hstep⟩ := measured Y i₀ I J U W l y p₀ pad cap hd hbudget hZ hs hi hr
    hobs ht ht' hK hu hstat
  refine ⟨y,hsel,hy,T,hT,?_⟩
  intro N hn R boxes₀ base xs E M₁ d₁
  obtain ⟨e,he⟩ := hfirst N hn R
  refine ⟨e,he,fun j i h => on_box Y i₀ I J U W l y p₀ pad cap hd hbudget hZ hs hi hr
    (N j) R i h,?_⟩
  intro j i h
  rw [funext (he j i)]
  exact hstep (N j) R i h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel
end
