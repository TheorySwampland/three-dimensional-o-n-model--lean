module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Cross.Power

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Block

/-! The correction is available on every stationary branch of this channel. It uses
the actual high-width letters after repricing and the same scalar at the base. -/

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

open High.Interpret (Stamp)
open Symmetry.Spatial (Strong Rotates)
open Meet.Terminal (rule)
open Letter.Period.Magnetic.Recovery (reprice)
open Gap.Broad (Buffer Solution)
open Gap.Broad.Exchange (Selected)

variable {v δ σ₀ T a₀ : ℝ}

local notation "Λ" => (A × Tag.Bits)

def Armed (X₀ : Supply κ Q Δ p d u μ) (sp : Spectrum Q Δ)
    (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    (g : Supply.Gap σ Q Δ d) (k M : ℕ) (ρ : Group3 →* Equiv.Perm A)
    (Y : Λ → Mass X₀.F u) (a₀ ε T v : ℝ) (L₀ : Length X₀.F u (scale X₀.F ℓ).val δ)
    {m : ℕ} {K : Reference.Channel (width m) Λ} (hc : Meet.Mixing.Interior K) : Prop :=
  let Y₀ := X₀.atWidth θ hθ
  let op := Y₀.replacement g sp k
  let z := Letter.Period.Magnetic.Recovery.Local.Start.initial Y₀.h X₀.c a₀ Δ
  let W := X₀.F.widen μ.val θ.val
  let R := reprice (F := X₀.F) (le_refl u) hw.le
  Carrier.Spin.Central m (Gap.Local.border m v) (rule hc) ∧
  Carrier.Tier.Respects (bits ρ) K ∧
  ∃ b : Buffer X₀.F m u (Length.width X₀.F δ) v,
  ∀ (Θ : Type) (_ : Fintype Θ) (S : Step X₀.F u Δ σ m Λ Θ),
    S.op = op → S.η = θ → S.mark = Tag.mark → Rotates (bits ρ) S.weights →
    ∀ U, S.Branch (Initial.Orbit.project (bits ρ)) Y U →
    Stationary.Stable S (Initial.Orbit.project (bits ρ)) Y z U →
    ‖U op.base‖ ≤ T → ε ≤ |op.scalar Tag.mark op.base (U op.base)| →
    let V := fun x => R ∘ U (W x)
    Strong (bits ρ) θ (U op.base) ∧
    ‖V X₀.base‖ ≤ T ∧ ε ≤ |(X₀.replacement g sp k).scalar Tag.mark X₀.base (V X₀.base)| ∧
    ContinuousAt V X₀.base ∧
    ∃ J₀ ≥ (1:ℝ), ∀ᶠ x in 𝓝 X₀.base,
      ∀ s : Stamp X₀.h X₀.m.a X₀.o x, X₀.Observed g k x s → Width.Preserved X₀ x →
      (∀ n w, Turn.Fixed μ w → Turn.Fixed μ (X₀.arc n x w)) ∧
      Strong (bits ρ) θ (U (W x)) ∧ Strong (bits ρ) μ (V x) ∧
      (∑ a, V x a = vacuum X₀.F u μ) ∧
      Precision.Activity.size (V x) ≤ (Fintype.card Λ:ℝ) * (T+1) ∧
      ∃ y : Solution b X₀.h (X₀.F.put X₀.o μ.width x) (V x) hc J₀
        (fraction L₀ μ * ((width m:ℝ)^M)⁻¹), Selected (bits ρ) y ∧ Continuous y.output

variable [Nonempty A] {Y : A × Tag.Bits → Mass X.F u} {ρ : Group3 →* Equiv.Perm A}
    {c C : ℝ}

include t J in
theorem arm (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10) (hg : Supply.Gap σ Q Δ d)
    (hp : X.F.period = (3:ℝ)^w)
    (L₀ : Length X.F u (scale X.F ℓ).val δ)
    (hd : (M:ℝ)+4 < d) (hs : Δ+4*σ < 3/2) (hη : Placement.loss X.F μ.val ≤ σ)
    (hr : 0 ≤ c) (hrt : c < v) (ht : v < u) (hC : 0 < C)
    (hε : 0 < ε) (hT : 0 < T) (k : ℕ) (a₀ : ℝ) (ρ : Group3 →* Equiv.Perm A) :
    let X₀ := X.atWidth μ (hw.le.trans hθ)
    ∀ᶠ N : ℕ in atTop,
      let m := level X₀ (tri w) N
      ∀ (K : Reference.Channel (width m) Λ) (hc : Meet.Mixing.Interior K),
        Expansion K Tag.mark Δ C c → Carrier.Tier.Respects (bits ρ) K →
        Armed X₀ sp hw hθ hg k M ρ Y a₀ ε T v L₀ hc := by
  intro X₀
  have hβ : X₀.F.period = width (tri w) := by
    rw [Gain.Ladder.width_tri,Nat.cast_pow,Nat.cast_ofNat]
    exact hp
  filter_upwards [Width.physical X₀ hw.le hθ t (J.ends.trans t.book_ends) L₀ hβ hg k hd hs
    hη hr hrt ht hC ρ hε hT] with N hN m K hc he hK
  obtain ⟨hh,b,hb⟩ := hN K hc he hK
  refine ⟨hh,hK,b,fun Θ inst S ho hη' hm hrot U hu hz h₁ h₂ => ?_⟩
  obtain ⟨h₃,h₄⟩ := hb Θ inst S ho hη' hm hrot Y U a₀ hu hz h₁ h₂
  obtain ⟨h₅,h₆,h₇,_⟩ := Width.stationary X₀ hw.le hθ sp hg k ho hη' hu h₁ h₂
  exact ⟨h₃,h₅,h₆,h₇,h₄⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
