module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Axis.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Measured

/-! Realize all directional stopping experiments on one price disk and an independent common scalar-table window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Acceleration.Start.Local (Coefficients PeriodReadout)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Critical
open scoped Classical Topology

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ p P d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    [FiniteDimensional ℝ (low Q Δ P)] {sp : Flow.Spectrum Q Δ} {r : ℕ}
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {r₀ r₁ L price : ℝ} {β l : ℕ} {c₀ : κ → Label r₀ r₁ →₀ ℝ}
    {d₀ : κ → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price)
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Report (Step Grading vacuum)
open Letter.Period.Magnetic.Recovery (reprice)
open Precision.Seed.Bare.Rooted (letterColumn graded_curve)
open Precision.Seed (Rows along rowPrice)
open Turn.Draw.Local (Panel TaggedAt StoppedAt)
open Gap.Broad (Buffer Solution)
open Gap.Broad.Exchange (Selected)
open Symmetry.Spatial (Strong)
open Critical.Interaction (Kernel)
open Meet.Terminal (rule)
open Precision.Chart.Child (word)
open scoped NNReal

variable {A : Type} [Fintype A] {m a j i k n ℓ b M k₀ : ℕ}
    {H δ σ C T P₁ D T₀ v₀ K₃ q₀ fee : ℝ}
    {s : Menu.Signal A X.F u Δ σ} {h : Slot.Room X.F u θ (X.F.ratio.val^3)}
    {hw : η.val < θ.val}
    (z : Menu.Column X s h hw.le (scale X.F ℓ).val m j i b k C T)
    (g : Cluster.Scheme X.F u (scale X.F ℓ).val H δ m a)
    (hp : Cluster.Paid X.F η a m H ((X.F.ratio.val^(a+n))^(3-d)) q₀)
    (L₀ : Length X.F u (scale X.F ℓ).val δ)
    (b₀ : Buffer X.F m u (Length.width X.F δ) v₀)
    {K : Reference.Channel (width m) A} (hc : Meet.Mixing.Interior K)
    {hgap : Supply.Gap σ Q Δ d}
    {ρ : Group3 →* Equiv.Perm A} {G : Grading X.F m}
    {U : Table.Map X.F.Tone → A → Mass X.F u}
    {p₀ : Law A} (pad : A)

local notation "r₂" => Subtype.val (scale X.F ℓ)
local notation "R₀" => (((width m:ℝ)^M)⁻¹)
local notation "A₀" => (‖X.m.lift n‖ + 1)
local notation "A₁" => Precision.Circuit.bound X.F η r₂ K₃
  (Precision.Circuit.allowance L₀ η A fee) A₀ a m

variable {k₁ k₂ B₁ cost : ℝ}
    {B W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (direction : W → B) (curve : B → Table.Map X.F.Tone)
    (I : W → Precision.Seed.Bare.Rooted X.F ((scale X.F ℓ).val*(1/2+δ)) (scale X.F ℓ).val H η θ B₁)

local notation "L₁" => Precision.Seed.allowance θ (k₁+k₂)
local notation "op" => (fun v : W => Precision.Seed.Bare.Rooted.system (I v) C L₁ g.geometry.positive.le)
local notation "trial" => (fun v : W => Euclidean.constant (op v))
local notation "path" => (fun v : W => fun t : ℝ => curve (t • direction v))
local notation "letters" => (fun v : W => fun t : ℝ => U (X.F.widen η.val θ.val (path v t)))
local notation "moving" => (fun v t i => Precision.Seed.Shrink.push ℓ g.small g.protect θ (letters v t i))
local notation "initial" => (fun i => Precision.Seed.Shrink.push ℓ g.small g.protect θ (s.input b i))
local notation "Q₀" => Precision.Chart.Child.word ℓ G h.upper h.fit.one θ (s.input b)
local notation "col" => letterColumn X z (rule hc 0) p₀ Q₀

variable (hv : ∀ v, ‖direction v‖ ≤ 1)
    (h₀ : curve 0 = X.base) (ha : AnalyticAt ℝ curve 0)


open Reference
open Translation.Reversal.Direct
open Experiment.Reading (groupedReader)
open Equator.Rigid (normalizedLaw)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

include hv h₀ ha in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6144 in
theorem experiments
    (h : Uniform (M := M) (P₁ := P₁) (D := D) (hw := hw) (hgap := hgap) (k₀ := k₀) (ρ := ρ) (G := G) (U := U)
      (p₀ := p₀) (fee := fee) (K₃ := K₃) z g hp L₀ b₀ hc pad direction curve I)
    (he : Turn.Equivariant sp X z ρ) (hs : X.F.ends = t.book.ends)
    (hI : ∀ v, Turn.Seed.Invariant (I v))
    (hm : ∀ᶠ τ in 𝓝 (0:ℝ), ∀ v,
      ∃ x ν K δ, Nonempty (Orbit.Measured t X hgap k₀ (path v τ) x ν K δ)) :
    ∃ K₂ > (0:ℝ),
      let K₁ := rowPrice z.source col K₂
      let L' := Precision.Seed.allowance θ (K₁+K₂)
      let ops := fun v : W => (I v).system C L' g.geometry.positive.le
      ∃ Y : ∀ v : W, Panel X z g (Euclidean.constant (ops v)) hp (path v) M P₁ D,
      ∃ cost disk ω : ℝ, 0 < cost ∧ 0 < disk ∧ 0 < ω ∧
      ∃ Z : ∀ v : W, Stack.Window (Start.Transfer.RealArc.sample X.F X.o η (path v)),
        (∀ v, (Y v).costBound = cost ∧ (Y v).disk = disk ∧ (Z v).radius = ω) ∧
        ∀ (α : ℝ) {ε G₀ : ℝ} (cap : Experiment.Capacity hc fee ε G₀),
          ∀ᶠ τ in 𝓝 (0:ℝ), ∀ v : W, (Y v).Controlled τ ∧
            TaggedAt X z g hp (I v) (path v) col initial (moving v) K₁ K₂ α (Y v) () τ ∧
            (∀ N R, StoppedAt X z g hp (I v) (path v) col initial (moving v) K₁ K₂ α (Y v) () N R τ) ∧
            Active (Y v) G () L₀ b₀ pad cap (I v) K₁ K₂ K₃ p₀ ρ (letters v τ) τ ∧
            ∀ (W₀ : Reader A) (D₀ : ℕ),
              Experiment.Rectified Q W₀ Δ ρ (fun N => Experiment.reach m (D₀*N) 1)
                (fun N => (Y v).trial ((groupedReader W₀ Δ m).sensor.draw (normalizedLaw Q))
                  (box (Experiment.reach m (D₀*N) 1)) () (stop (D₀*N))) τ := by
  obtain ⟨K₂,hK₂,Y,⟨cost,disk,hc₀,hdisk,hY⟩,hread,hactive⟩ := h
  obtain ⟨ω,B',hω,hZ⟩ := Stack.sampled_directions X.F X.o η h₀ ha
  let Z := fun v => (hZ (direction v) (hv v)).choose
  refine ⟨K₂,hK₂,Y,cost,disk,ω,hc₀,hdisk,hω,Z,?_,?_⟩
  · exact fun v => ⟨(hY v).1,(hY v).2,(hZ _ (hv v)).choose_spec.1⟩
  intro α ε G₀ cap
  have hctl : ∀ᶠ τ in 𝓝 (0:ℝ), ∀ v, (Y v).Controlled τ :=
    (hread α).mono fun _ h v => (h v).1
  have hr := Turn.Draw.uniform_cubes t hs direction hv hw h₀ ha z g hp he hI
    (Precision.Seed.allowance θ (rowPrice z.source col K₂+K₂)) Y hctl
  filter_upwards [hread α,hactive cap,hm,hr] with τ h₁ h₂ h₃ h₄ v
  obtain ⟨_,_,_,_,⟨w⟩⟩ := h₃ v
  obtain ⟨hctl,htg,hstop⟩ := h₁ v
  refine ⟨hctl,htg,hstop,h₂ v (hI v) w.token.stamp w.observed w.preserved,?_⟩
  exact h₄ v w.signed w.token

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live
end
