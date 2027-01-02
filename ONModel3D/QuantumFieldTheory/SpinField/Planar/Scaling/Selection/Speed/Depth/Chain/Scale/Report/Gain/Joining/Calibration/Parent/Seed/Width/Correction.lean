module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Regular.Branch

/-! Select the wide singleton correction on the original high-width branch.
Its price is fixed before sampling and its output uses the weak-width activity norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width

open Finset Filter Network Network.Flow
open Slot (Mass)
open Network.Eliminate (low)
open Recovery.Letter
open Restart.Symmetry (Group3 bits)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery (reprice)
open Report (Step colors vacuum)
open Symmetry.Spatial (Strong Rotates fixed_along)
open Initial.Orbit (project)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] {η θ : Wide}
    {u d Δ p σ ε H : ℝ}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} [FiniteDimensional ℝ (low Q Δ p)]
    (X : High.Supply κ Q Δ p d u η)
    (hw : η.val ≤ θ.val) (hθ : θ.val ≤ 1/10)

local notation "Λ" => (A × Tag.Bits)
local notation "Y" => X.atWidth θ hθ
local notation "R" => reprice (F := X.F) (le_refl u) hw
local notation "w" => X.F.widen η.val θ.val

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration (level)
open Acceleration.Menu (level_limit)
open Meet.Terminal (rule)
open Gap.Broad (Buffer Solution regular_calibration)
open Gap.Broad.Exchange (Selected select_regular)

variable [Nonempty A] {β M : ℕ} {v r t C τ : ℝ}

set_option maxHeartbeats 1500000 in
theorem correction (W : Gap.Broad.Width X.F u v) (hβ : X.F.period = width β)
    (sp : Spectrum Q Δ) (g : High.Supply.Gap σ Q Δ d) (k : ℕ)
    (hd : (M:ℝ)+4 < d) (hs : Δ+4*σ < 3/2) (hη : Placement.loss X.F η.val ≤ σ)
    (hr : 0 ≤ r) (hrt : r < t) (ht : t < u) (hC : 0 < C)
    (ρ : Group3 →* Equiv.Perm A) (hε : 0 < ε) (hH : 0 < H) (hτ : 0 < τ) :
    let op := (Y).replacement g sp k
    ∀ᶠ N : ℕ in atTop,
      let m := level X β N
      ∀ (K : Reference.Channel (width m) Λ) (hc : Meet.Mixing.Interior K),
        Expansion K Tag.mark Δ C r → Carrier.Tier.Respects (bits ρ) K →
        Carrier.Spin.Central m (Gap.Local.border m t) (rule hc) ∧
        ∃ b : Buffer X.F m u v t,
        ∀ (Θ : Type) (_ : Fintype Θ) (S : Step X.F u Δ σ m Λ Θ),
          S.op = op → S.η = θ → S.mark = Tag.mark → Rotates (bits ρ) S.weights →
          ∀ Z U a, S.Branch (project (bits ρ)) Z U →
          Stationary.Stable S (project (bits ρ)) Z
            (Letter.Period.Magnetic.Recovery.Local.Start.initial (Y).h X.c a Δ) U →
          ‖U op.base‖ ≤ H → ε ≤ |op.scalar Tag.mark op.base (U op.base)| →
          ∃ J ≥ (1:ℝ), ∀ᶠ x in 𝓝 X.base,
            ∀ T : High.Interpret.Stamp X.h X.m.a X.o x, X.Observed g k x T → Preserved X x →
            Turn.Compresses θ op (w x) →
            Strong (bits ρ) θ (U (w x)) ∧ Strong (bits ρ) η (R ∘ U (w x)) ∧
            (∑ a, R (U (w x) a) = vacuum X.F u η) ∧
            ∃ z : Solution b X.h (X.F.put X.o η.width x) (R ∘ U (w x)) hc J
              (τ * ((width m:ℝ)^M)⁻¹), Selected (bits ρ) z ∧ Continuous z.output := by
  intro op
  obtain ⟨G,hG⟩ := regular_calibration X W hβ sp g k
    (by linarith only [hd,Nat.cast_nonneg (α := ℝ) M]) hs hη hr hrt ht hC
    (Tag.mark : Fin 2 → Λ → ℝ) hε hH
  have he := Gap.Ready.rate (M := M) (Δ := Δ) (d := d)
    (by linarith only [hs,g.positive,hd]) hτ G
  filter_upwards [hG,(level_limit X hβ).eventually he] with N hN hrate
  intro m K hc hex hK
  obtain ⟨hh,b,hb⟩ := hN K hc hex
  refine ⟨hh,b,fun Θ _ S ho hη' hm hrot Z U a hU hZ hu ha => ?_⟩
  obtain ⟨hu',ha',hV,ht₀⟩ := stationary X hw hθ sp g k ho hη' hU hu ha
  obtain ⟨J,hJ,h⟩ := hb _ hu' ha'
  have hf := covariance X hw hθ sp g k ho hη' hm hrot a hU hZ
  refine ⟨J,hJ,?_⟩
  filter_upwards [ht₀,(tendsto_id.prodMk_nhds hV.tendsto).eventually h,hf]
    with x h₀ h₁ h₂ T hT hv hcomp
  obtain ⟨hst,hsw⟩ := h₂ hcomp
  obtain ⟨y,hy⟩ := h₁ h₀.1 h₀.2 T hT
  exact ⟨hst,hsw,h₀.1,select_regular (Gap.invariant T hT.magnetic.similar) hv hsw hK (y.relax hrate) hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width
end
