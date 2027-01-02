module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Arm

/-! Fix the fee and buffer before taking samples. The common stamp on the actual sequence supplies both physical hypotheses of the correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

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
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Report (Step vacuum)
open Letter.Period.Magnetic.Initial
open Gain.Ladder (tri)

variable {A : Type} [Fintype A] {σ ε : ℝ} {w M k ℓ : ℕ}
open Critical.Interaction (Kernel)
open Meet.Terminal (rule)
open Symmetry.Spatial (Strong Rotates)
open Letter.Period.Magnetic.Recovery (reprice)
open Gap.Broad (Buffer Solution)
open Gap.Broad.Exchange (Selected)

variable {X₀ : Supply κ Q Δ p d u μ}
    {Θ : Type} [Fintype Θ] {m : ℕ}
    {ρ : Group3 →* Equiv.Perm A} {S : Step X₀.F u Δ σ m (A × Tag.Bits) Θ}
    {Y : A × Tag.Bits → Mass X₀.F u}
    {U : Table.Map X₀.F.Tone → A × Tag.Bits → Mass X₀.F u}
    {K : Reference.Channel (width m) (A × Tag.Bits)} {hc : Meet.Mixing.Interior K}
    {δ v a₀ T : ℝ} {L₀ : Length X₀.F u (scale X₀.F ℓ).val δ}
    {hw : μ.val < θ.val} {hθ : θ.val ≤ 1/10} {g : Supply.Gap σ Q Δ d}

local notation "Λ" => (A × Tag.Bits)
local notation "Z" => X₀.atWidth θ hθ
local notation "R₀" => Supply.replacement (Z) g sp k

theorem select (hA : Armed X₀ sp hw hθ g k M ρ Y a₀ ε T v L₀ hc)
    (ho : S.op = R₀) (hη : S.η = θ) (hm : S.mark = Tag.mark)
    (hr : Rotates (bits ρ) S.weights)
    (hu : S.Branch (Initial.Orbit.project (bits ρ)) Y U)
    (hs : Stationary.Stable S (Initial.Orbit.project (bits ρ)) Y
      (Letter.Period.Magnetic.Recovery.Local.Start.initial (Z).h X₀.c a₀ Δ) U)
    (hy : ‖U (R₀).base‖ ≤ T) (ht : ε ≤ |(R₀).scalar Tag.mark (R₀).base (U (R₀).base)|) :
    let W := X₀.F.widen μ.val θ.val
    let V := fun x => reprice (F := X₀.F) (le_refl u) hw.le ∘ U (W x)
    Carrier.Spin.Central m (Gap.Local.border m v) (rule hc) ∧
    Carrier.Tier.Respects (bits ρ) K ∧
    Strong (bits ρ) θ (U (R₀).base) ∧
    ‖V X₀.base‖ ≤ T ∧ ε ≤ |(X₀.replacement g sp k).scalar Tag.mark X₀.base (V X₀.base)| ∧
    ContinuousAt V X₀.base ∧
    ∃ b : Buffer X₀.F m u (Length.width X₀.F δ) v, ∃ fee ≥ (1:ℝ),
    ∀ (curve : ℝ → Table.Map X₀.F.Tone), curve 0 = X₀.base → AnalyticAt ℝ curve 0 →
    ∀ (x : ℝ → Table.Map t.frame.Tone)
      (I : Type*) (l₀ : Filter I) (z : I → ℝ) (ν : I → FieldLaw 2)
      (K₁ : I → Kernel 2) (δ₁ : I → ℝ), Tendsto z l₀ (𝓝[≠] 0) →
      (∀ᶠ i in l₀, Nonempty (Measured t X₀ g k (curve (z i)) (x (z i)) (ν i) (K₁ i) (δ₁ i))) →
      ∀ᶠ i in l₀, let y := curve (z i)
        (∀ n w, Turn.Fixed μ w → Turn.Fixed μ (X₀.arc n y w)) ∧
        Strong (bits ρ) θ (U (W y)) ∧ Strong (bits ρ) μ (V y) ∧
        (∑ a, V y a = vacuum X₀.F u μ) ∧
        Precision.Activity.size (V y) ≤ (Fintype.card Λ:ℝ) * (T+1) ∧
        ∃ y₀ : Solution b X₀.h (X₀.F.put X₀.o μ.width y) (V y) hc fee
          (fraction L₀ μ * ((width m:ℝ)^M)⁻¹), Selected (bits ρ) y₀ ∧ Continuous y₀.output := by
  intro W V
  obtain ⟨hcenter,hK,b,hb⟩ := hA
  obtain ⟨hbase,h₁,h₂,h₃,fee,hfee,hf⟩ := hb Θ _ S ho hη hm hr U hu hs hy ht
  refine ⟨hcenter,hK,hbase,h₁,h₂,h₃,b,fee,hfee,?_⟩
  intro curve h₀ ha x I l₀ z ν K₁ δ₁ hz hx
  have he := ha.continuousAt.tendsto.comp (hz.mono_right nhdsWithin_le_nhds)
  rw [h₀] at he
  filter_upwards [he.eventually hf,hx] with i hi hread
  obtain ⟨w⟩ := hread
  exact hi w.token.stamp w.observed w.preserved

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
