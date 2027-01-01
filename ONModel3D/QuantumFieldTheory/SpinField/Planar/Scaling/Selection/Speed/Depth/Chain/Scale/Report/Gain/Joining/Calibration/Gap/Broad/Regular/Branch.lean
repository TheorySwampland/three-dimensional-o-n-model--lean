module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Real

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Regular.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Regular.Rate

/-! Keep the continuous representative at the selected point.
 The same true graph branch supports the mixed exterior correction at every sufficiently large width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange

open Finset Filter Network Network.Flow
open Slot (Mass)
open Network.Eliminate (low)
open Recovery.Letter
open Restart.Symmetry (Group3 bits)
open Letter.Period.Magnetic

open Report (Step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration (level)
open Carrier.Spin (Central)
open Meet.Terminal (rule)
open Symmetry.Spatial (Rotates fixed_along)
open Symmetry.Cube (PhysicalLaw preserves)
open Initial.Orbit (project)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] {η : Wide}
    {v u t d Δ p σ C τ ε H r : ℝ} {M : ℕ}
    [Nonempty A] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} [FiniteDimensional ℝ (low Q Δ p)]
    (X : High.Supply κ Q Δ p d u η) {β : ℕ}

local notation "Λ" => (A × Tag.Bits)

set_option maxHeartbeats 1100000 in
theorem regular (W : Width X.F u v) (hβ : X.F.period = width β)
    (sp : Spectrum Q Δ) (g : High.Supply.Gap σ Q Δ d) (k : ℕ)
    (hd : (M:ℝ)+4 < d) (hs : Δ+4*σ < 3/2) (hη : Placement.loss X.F η.val ≤ σ)
    (hr : 0 ≤ r) (hrt : r < t) (ht : t < u) (hC : 0 < C)
    (ρ : Group3 →* Equiv.Perm A) (hε : 0 < ε) (hH : 0 < H) (hτ : 0 < τ) :
    let R := X.replacement g sp k
    ∀ᶠ N : ℕ in atTop,
      let m := level X β N
      ∀ (K : Reference.Channel (width m) Λ) (hc : Meet.Mixing.Interior K),
        Expansion K Tag.mark Δ C r → Carrier.Tier.Respects (bits ρ) K →
        Central m (Gap.Local.border m t) (rule hc) ∧
        ∃ b : Buffer X.F m u v t,
        ∀ (Θ : Type) (_ : Fintype Θ) (S : Step X.F u Δ σ m Λ Θ),
          S.op = R → S.η = η → S.mark = Tag.mark → Rotates (bits ρ) S.weights →
          ∀ Y U a, S.Branch (Initial.Orbit.project (bits ρ)) Y U →
          Stationary.Stable S (Initial.Orbit.project (bits ρ)) Y (Letter.Period.Magnetic.Recovery.Local.Start.initial X.h X.c a Δ) U →
          ‖U R.base‖ ≤ H → ε ≤ |R.scalar Tag.mark R.base (U R.base)| →
          ∃ J ≥ (1:ℝ), ∀ᶠ x in 𝓝 X.base,
            ∀ T : High.Interpret.Stamp X.h X.m.a X.o x, X.Observed g k x T → PhysicalLaw X x T → Turn.Compresses η R x →
            ∃ z : Solution b X.h (X.F.put X.o η.width x) (U x) hc J (τ * ((width m:ℝ)^M)⁻¹),
              Selected (bits ρ) z ∧ Continuous z.output := by
  intro R
  filter_upwards [Broad.regular_branch X W hβ sp g k hd hs hη hr hrt ht hC ρ hε hH hτ]
    with N hN m K hc hex hK
  obtain ⟨hh,b,hb⟩ := hN K hc hex
  refine ⟨hh,b,fun Θ _ S hop he hm hw Y U a hu hz h₂ h₃ => ?_⟩
  obtain ⟨J,hJ,h⟩ := hb Θ _ S hop he Y U hu h₂ h₃
  refine ⟨J,hJ,?_⟩
  have hf := fixed_along X.h X.c a he hu hz hw hm X.o (by rw [hop]; rfl)
  rw [hop] at hf
  filter_upwards [h,hf] with x hx hy T hT hv hcomp
  obtain ⟨hc',hi,μ,f,δ,hl,hf,ho⟩ := hv
  have hv := preserves T hc' hi hl hf ho
  have hs : Mark.Similar T.L := by rw [hl]; exact Network.Flow.Grade.law_similar hf.conformal
  obtain ⟨y,hy₀⟩ := hx T hT
  exact select_regular (Gap.invariant T hs) hv (hy hcomp) hK y hy₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange
end
