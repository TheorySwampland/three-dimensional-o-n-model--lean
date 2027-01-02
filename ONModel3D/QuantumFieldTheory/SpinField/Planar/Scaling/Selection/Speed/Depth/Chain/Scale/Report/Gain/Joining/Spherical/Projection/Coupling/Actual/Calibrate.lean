module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Columns
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Both

/-! All sufficiently late samples on the same trajectory supply both
weighted projection estimates and the actual station at each chosen stride. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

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

theorem calibrate (hd : 3 < d) (hu : p ≤ 3) (hΔ : Δ ≤ p)
    (hg : Supply.Gap θ Q Δ d) (hγ : Δ+4*θ ≤ d)
    (hσ : 0 < σ ∧ 6*σ ≤ d-3 ∧ 6*σ ≤ (3+4*θ)-3)
    (hw : X.F.period = (3:ℝ)^w)
    (hv : Tendsto v f (𝓝 X.base))
    (hr : ∀ᶠ i in f, ∃ b : Grade.Raw t.gain t.book μ C (bound X) Δ,
      Observed t X (L₀ i) (δ₀ i) (x i) (v i) b) :
    ∃ P₀ : ℝ, ∀ D δ p₀ : ℝ, M.exponent + max d (3+4*θ) ≤ p₀ →
      ∃ r : Cost k₁, ∀ᶠ m : ℕ in atTop,
        Stride r (N^(m+1)) M.exponent p₀ D δ K σ d ∧
        Stride r (N^(m+1)) M.exponent p₀ D δ K σ (3+4*θ) ∧
        ∀ e > (0:ℝ), ∀ᶠ i in f, ∃ b : Grade.Raw t.gain t.book μ C (bound X) Δ,
          Observed t X (L₀ i) (δ₀ i) (x i) (v i) b ∧
          Coupling.Tower.Measurement X sp M K s b (v i) m (N^(m+1)) ∧
          Prepared X sp hp j ev h.configured.geometry h.configured.size s H
            r θ P₀ (N^(m+1)) m (v i) e := by
  obtain ⟨P₀,hP⟩ := Chamber.both X sp hp j ev h.configured.geometry h.configured.size s H
    (low_sign t J) hd hu hΔ hg hγ h.size hσ hw (ratio t J)
  refine ⟨P₀,fun D δ p₀ hp₀ => ?_⟩
  obtain ⟨r,hb⟩ := hP D δ p₀ hp₀
  refine ⟨r,?_⟩
  filter_upwards [hb] with m hm
  refine ⟨hm.1,hm.2.1,fun e he => ?_⟩
  have hn : (↑(3^(w*X.F.long):ℕ) : ℝ) = X.F.ratio.val := (Precision.Seed.Bare.Rooted.ratio_three hw).symm
  have ht : ((N^(m+1):ℕ):ℝ) = X.F.ratio.val^(m+1) := by rw [Nat.cast_pow,hn]
  filter_upwards [hr,hv.eventually (hm.2.2 e he),
    hv.eventually (measured t h.configured h.size h.enough ht)] with i hi hs ht'
  obtain ⟨b,hb'⟩ := hi
  exact ⟨b,hb',ht' b hb',hs⟩

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
