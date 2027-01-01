module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Real

/-! First choose the required saving. Then at all sufficiently
large parent widths, select the interior region and a common fee
for every nearby real sample of the same stationary branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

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
open Gap.Ready (Solution)
open Initial.Orbit (project)
open scoped Classical Topology

variable {A κ : Type} [Fintype A] {η : Wide}
    {u t d Δ p σ C τ ε H r : ℝ} {M : ℕ}
    [Nonempty A] [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} [FiniteDimensional ℝ (low Q Δ p)]
    (X : High.Supply κ Q Δ p d u η) {β : ℕ}

local notation "Λ" => (A × Tag.Bits)

set_option maxHeartbeats 1100000 in
theorem branch (hβ : X.F.period = width β)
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
        ∃ b : Gap.Physical.Block X.F m u t,
        ∀ (Θ : Type) (_ : Fintype Θ) (S : Step X.F u Δ σ m Λ Θ),
          S.op = R → S.η = η → S.mark = Tag.mark → 1 < S.clearance →
          S.weights.Realizes K S.mark S.r →
          ∀ Y U a, S.Branch (Initial.Orbit.project (bits ρ)) Y U →
          Stationary.Stable S (Initial.Orbit.project (bits ρ)) Y (Letter.Period.Magnetic.Recovery.Local.Start.initial X.h X.c a Δ) U →
          ‖U R.base‖ ≤ H → ε ≤ |R.scalar Tag.mark R.base (U R.base)| →
          ∃ J ≥ (1:ℝ), ∀ᶠ x in 𝓝 X.base,
            ∀ T : High.Interpret.Stamp X.h X.m.a X.o x, X.Observed g k x T → PhysicalLaw X x T →
            ∃ z : Solution b X.h (X.F.put X.o η.width x) (U x) hc J (τ * ((width m:ℝ)^M)⁻¹),
              Selected (bits ρ) z := by
  intro R
  filter_upwards [Gap.Ready.branch X hβ sp g k hd hs hη hr hrt ht hC ρ hε hH hτ]
    with N hN m K hc hex hK
  obtain ⟨hh,b,hb⟩ := hN K hc hex
  refine ⟨hh,b,fun Θ _ S hop he hm h₁ hk Y U a hu hz h₂ h₃ => ?_⟩
  obtain ⟨J,hJ,h⟩ := hb Θ _ S hop he Y U hu h₂ h₃
  refine ⟨J,hJ,?_⟩
  have h₄ : 3 ≤ d := by linarith only [hd,Nat.cast_nonneg (α := ℝ) M]
  have h₅ : Δ+2*σ ≤ 3 := by linarith only [hs,g.positive]
  filter_upwards [h,real (b := b) (J := J) (C := τ * ((width m:ℝ)^M)⁻¹)
    X sp g h₄ h₅ hop he hm hu hz hk hK h₁ hc] with x hx hy T hT hv
  exact hy T hT hv (hx T hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
