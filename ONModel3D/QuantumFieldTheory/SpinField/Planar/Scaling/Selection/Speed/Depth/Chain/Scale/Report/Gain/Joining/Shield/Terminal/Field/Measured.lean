module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Field.Widen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Measured

/-! At every late sample of the original stationary sequence, recover all finite pattern probabilities at once using the same token that drives the calibrated field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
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
    {t : Grade.Template sp e q y r₀ r₁ L β l c₀ d₀ price}
    {η μ θ : Wide} {X : Supply κ Q Δ p d u η}


set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
open Critical.Interaction (Kernel UnitTwoPoint)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Report (Step vacuum)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open MeasureTheory Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Field.Symmetry (Covariant Compatible)
open Slot (Mass)

variable {A Θ : Type} [Fintype A] [Fintype Θ]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    {m k : ℕ} {σ r' : ℝ} {L' : Initial.Layout X.F u r'}
    {K : Channel (width m) (A × Tag.Bits)} {T : Reader (A × Tag.Bits)}
    {Y : ℝ → A × Tag.Bits → Mass X.F u}
    {U : Table.Map X.F.Tone → A × Tag.Bits → Mass X.F u}
    (hw : η.val ≤ θ.val) (hθ : θ.val ≤ 1/10)
    (S : Step X.F u Δ σ m (A × Tag.Bits) Θ)
    (ρ : Group3 →* Equiv.Perm A)
    {I : Type*} {l₀ : Filter I}
    {b : I → Table.Map X.F.Tone} {x : I → Table.Map t.frame.Tone}
    {E : I → Kernel 2} {z : I → ℝ} {P₀ : I → FieldLaw 2} {N : I → Letters (A × Tag.Bits)}
    {G : I → Reference.Source} {B : I → Reference.Table (A × Tag.Bits)}

local notation "W" => Initial.Orbit.project (F := X.F) (u := u) (bits ρ)
local notation "V" => X.atWidth θ hθ
local notation "w" => X.F.widen η.val θ.val

include hw in
theorem frequencies (g : Supply.Gap σ Q Δ d)
    (hd : 3 ≤ d) (hg : Δ+4*σ < 3/2)
    (hl : Placement.loss X.F θ.val ≤ σ)
    (ho : S.op = (V).replacement g sp k) (hmark : S.mark = Tag.mark)
    (ht : S.η = θ) (hc : Meet.Mixing.Interior K)
    (hk : S.weights.Realizes K S.mark S.r) (hK : Compatible (bits ρ) K)
    (hclear : 1 < S.clearance) (hcov : Covariant (bits ρ) T)
    (ha : AnalyticAt ℝ Y Δ) (hY : ∀ z, ∑ a, Y z a = vacuum X.F u θ)
    (hr : ∀ z, |z-Δ| ≤ σ → Initial.Moving.Certified L' θ z (Y z) T)
    (hA : Calibration.Stationary.Attracts S W (W (Y Δ)) U)
    (hb : Tendsto b l₀ (𝓝 X.base))
    (he : ∀ᶠ i in l₀, Nonempty (Measured t X g k (b i) (x i) (P₀ i) (E i) (z i)))
    (hu : ∀ᶠ i in l₀, UnitTwoPoint (E i) (z i))
    (hreal : ∀ᶠ i in l₀, Realization K T (G i) (B i) (P₀ i) (N i))
    (hπ : ∀ᶠ i in l₀, Spherical.SignedLaw (P₀ i)) :
    ∀ᶠ i in l₀, ∀ a : Letter.Pattern (A × Tag.Bits),
      Cylinder.read X.h.fit.one X.h.upper θ X.o (w (b i))
        (Cylinder.alphabet X.h.fit.one (Precision.Visit.reader_width X) X.h.upper θ (U (w (b i))) a) =
        Letter.frequency (N i) a := by
  have hf := Precision.Visit.lifted_frequency X hw hθ S ρ sp g hd hg hl ho hmark ht hc hk
    hK hclear hcov ha hY hr hA
  filter_upwards [hb.eventually hf,he,hu,hreal,hπ] with i hi he' hu' hreal' hπ' a
  obtain ⟨e₀⟩ := he'
  exact hi e₀.token.stamp e₀.observed e₀.preserved e₀.token.kernel
    (Grade.Raw.symmetric e₀.token.exchangeable) hu' e₀.token.conformal hreal' hπ'
    e₀.data.moments a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
