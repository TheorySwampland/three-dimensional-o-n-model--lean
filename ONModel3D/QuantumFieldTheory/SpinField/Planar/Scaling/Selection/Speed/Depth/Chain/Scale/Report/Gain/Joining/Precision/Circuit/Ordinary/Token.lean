module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Balance

/-! The actual branch of letters recovers an ordinary parent against every admissible exterior at the token's own weak table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary

open Filter Network Network.Flow Acceleration Calibration
open Network.Eliminate (low Label)
open High (Supply)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Critical
open Critical.Interaction (Kernel)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery (reprice)
open Report (Step)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Terminal (rule)
open Slot (Mass)
open scoped Topology Classical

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
    {η θ : Wide} (X : Supply κ Q Δ p d u η) (hw : η.val ≤ θ.val) (hθ : θ.val ≤ 1/10)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {A Θ : Type} [Fintype A] [Fintype Θ] {m k : ℕ} {σ v₀ : ℝ}
    {ρ : Group3 →* Equiv.Perm A}
    {K : Reference.Channel (width m) (A × Tag.Bits)}
    {S : Step X.F u Δ σ m (A × Tag.Bits) Θ}
    {Y : A × Tag.Bits → Mass X.F u}
    {U : Table.Map X.F.Tone → A × Tag.Bits → Mass X.F u}
    (g : High.Supply.Gap σ Q Δ d)
    (hd : 3 ≤ d) (hgap : Δ+2*σ ≤ 3)
    (ho : S.op = (X.atWidth θ hθ).replacement g sp k) (he : S.η = θ) (hm : S.mark = Tag.mark)
    (hk : S.weights.Realizes K S.mark S.r) (hb : Carrier.Tier.Respects (bits ρ) K)
    (hc : Meet.Mixing.Interior K) (hclear : 1 < S.clearance) (ht : S.r ≤ v₀)
    (hu : S.Branch (Initial.Orbit.project (bits ρ)) Y U)

local notation "V₀" => (fun x => reprice (F := X.F) (le_refl u) hw ∘ U (X.F.widen η.val θ.val x))
local notation "O₀" => X.F.put X.o η.width
include hd hgap ho he hm hk hb hclear ht hu

theorem stationary :
    ∀ᶠ a in 𝓝 X.base, ∀ {x : Table.Map t.frame.Tone} {K₀ : Kernel 2} {δ₀ : ℝ}
      (v : Parent.Seed.Orbit.Token t X a x K₀ δ₀),
      Spherical.Moment.Signed K₀ → X.Observed g k a v.stamp →
      ∀ (b : Gap.Physical.Block X.F m u v₀) (pad : A × Tag.Bits),
        Stationary X.h b (V₀ a) pad (rule hc 0) (O₀ a) := by
  filter_upwards [Parent.Free.physical X hw hθ sp g hd hgap ho he hm hk hb hc hclear ht hu]
    with a ha
  intro x K₀ δ₀ v hv hobs b pad
  exact ha v.stamp hobs (v.preserved hv) b pad

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary
end
