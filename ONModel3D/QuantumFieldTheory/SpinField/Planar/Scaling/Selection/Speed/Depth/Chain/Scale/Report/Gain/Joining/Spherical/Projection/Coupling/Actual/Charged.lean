module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Calibrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Accurate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Static.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Plan

/-! Couple both physical strides to the same analytic pressure budget and low accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual

open Network Network.Flow
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Calibration.Parent.Seed
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open Critical.Interaction (UnitTwoPoint Kernel)
open Filter
open scoped Classical Topology Ring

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
    {η μ : Wide} {X : Supply κ Q Δ p d u η}
    (J : Transport t.result.valid t.result.bound t.gain X)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Registration
open Pressure.Convolution.Raw (Priced)
open Footprint (SeedPair)
open Mixed.Magnetic (mark width)

variable {U K ε C : ℝ}
    {kit : Atlas.Column.Kit X.F u Δ η} (c : Atlas.Column.Selected X kit)

open Chamber (Stride Prepared)
open Projection.Tower (Cost)

variable [FiniteDimensional ℝ (low Q Δ Δ)] {M : Model t.frame} {s : Spacing}
    {σ θ : ℝ} {w : ℕ} (h : Registered t c μ C U K ε M s)
    (hp : 0 ≤ p) (j : SeedPair M sp c (128*K)⁻¹)
    {I : Type*} {f : Filter I}
    {x : I → Table.Map t.frame.Tone} {v : I → Table.Map X.F.Tone}
    {L₀ : I → Kernel 2} {δ₀ : I → ℝ}

local notation "N" => ((3:ℕ)^(w*X.F.long))
local notation "ev" => even t J
local notation "S₀" => Coupling.sectionMap X sp
local notation "H" => Patch.sizeFee t.frame t.book μ C M
local notation "k₁" => (1+Chamber.reserve X sp hp j ev)

open Pressure.Grid.Actual (reserve)

theorem charged (hd : 3 < d) (hu : p ≤ 3) (hΔ : Δ ≤ p)
    (hg : Supply.Gap θ Q Δ d) (hγ : Δ+4*θ ≤ d)
    (hσ : 0 < σ ∧ 6*σ ≤ d-3 ∧ 6*σ ≤ (3+4*θ)-3)
    (hs : σ ≤ 1/8) (hw : X.F.period = (3:ℝ)^w)
    (hv : Tendsto v f (𝓝 X.base))
    (hr : ∀ᶠ i in f, ∃ b : Grade.Raw t.gain t.book μ C (bound X) Δ,
      Observed t X (L₀ i) (δ₀ i) (x i) (v i) b) :

    ∃ P₀ D p₀ : ℝ, Coupling.price X S₀ M K H s P₀ ≤ D ∧
      ∀ᶠ k : ℕ in atTop, ∃ δ ≥ (0:ℝ), ∃ r : Cost k₁, ∀ ξ > (0:ℝ), ∀ᶠ m : ℕ in atTop,
        Static.Ready M (N^(m+1)) k (reserve M X) D p₀ δ d σ ∧
        Stride r (N^(m+1)) M.exponent p₀ D δ K σ d ∧
        Stride r (N^(m+1)) M.exponent p₀ D δ K σ (3+4*θ) ∧
        ∀ e > (0:ℝ), ∀ᶠ i in f, ∃ b : Grade.Raw t.gain t.book μ C (bound X) Δ,
          Observed t X (L₀ i) (δ₀ i) (x i) (v i) b ∧
          Prepared X sp hp j ev h.configured.geometry h.configured.size s H
            r θ P₀ (N^(m+1)) m (v i) e ∧
          ∃ w : Coupling.Tower.Measurement X sp M K s b (v i) m (N^(m+1)), w.Accurate ξ := by
  obtain ⟨P₀,hP⟩ := calibrate t J c h hp j hd hu hΔ hg hγ hσ hw hv hr
  let D := max 1 (Coupling.price X S₀ M K H s P₀)
  let p₀ := max 0 (M.exponent + max d (3+4*θ))
  have hD : 1 ≤ D := le_max_left ..
  have hp₀ : M.exponent + max d (3+4*θ) ≤ p₀ := le_max_right ..
  have hN : 1 < N := (Precision.Seed.Bare.Rooted.odd_ratio hw X.large).1
  have hm : 24 ≤ 4*M.radius := h.size.trans_eq h.configured.size
  have hc : 1 ≤ reserve M X := le_max_left ..
  have hd' : 0 ≤ d := (show (0:ℝ) < 3 by norm_num).le.trans hd.le
  have hh := Static.ready hm hc hD (show 0 ≤ p₀ from le_max_left ..) hd'
    ((add_le_add le_rfl (le_max_left ..)).trans hp₀) hσ.1 hs hN
  refine ⟨P₀,D,p₀,le_max_right ..,?_⟩
  filter_upwards [hh] with k hk
  obtain ⟨δ,hδ,ht⟩ := hk
  obtain ⟨r,hb⟩ := hP D δ p₀ hp₀
  refine ⟨δ,hδ,r,fun ξ hξ => ?_⟩
  filter_upwards [ht,hb,Coupling.Tower.Measurement.accurate X sp M K s t.book μ C hξ]
    with m h₁ h₂ h₃
  refine ⟨h₁,h₂.1,h₂.2.1,fun e he => ?_⟩
  filter_upwards [h₂.2.2 e he,hv.eventually h₃] with i hi h₄
  obtain ⟨b,h₅,w,h₆⟩ := hi
  exact ⟨b,h₅,h₆,w,h₄ w⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual
end
