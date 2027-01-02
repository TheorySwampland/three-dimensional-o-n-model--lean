module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Multiple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Scheduled

/-! Fix both legal widths below the common first-reading scale and retain every late condition on the actual enlarged block. -/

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

open Precision.Seed.Bare.Rooted.Stable
open Speed.Depth.Chain.Lookup.Symmetry
open Letter.Packet.Field.Symmetry (Compatible)
open Reference (Reader)

variable {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}


variable {t J}

theorem ArmedScheduled.run {P₀ : Stationary.Support ψ f g D}
    {ρ : Group3 →* Equiv.Perm A} {T₁ : Reader (A × Tag.Bits)}
    {hε : 0 < ε} {aux : ℕ → Prop} {j₀ k₀ : ℕ} {ζ : Wide}
    (hs : ArmedScheduled t J w σ P₀ ρ T₁ hε aux)
    (hw₀ : w = j₀*k₀) (hk₀ : 0 < k₀) (hf : X.F.period = (width (tri w) : ℝ))
    (P : ℕ → Prop) (hp : ∀ᶠ j in atTop, P j) (hz : 0 < ζ.val) :
    ∃ v ∈ Set.Ioo P₀.outer u, ∃ μ θ : Wide, 0 < μ.val ∧ θ.val < ζ.val ∧ μ.val = θ.val/2 ∧
      ∃ (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10), Placement.loss X.F θ.val ≤ σ ∧
      ScheduleAt t J w σ P₀ ρ T₁ hε
        (fun m => aux m ∧ ∃ j > (0:ℕ), m = tri (j₀*j) ∧ P j ∧
          ∃ i > (0:ℕ), width m = (3^w)^i) v hw hθ := by
  obtain ⟨v,hv,hs⟩ := hs
  obtain ⟨x,⟨μ,θ,hμ,hm,ht,hw,hθ,h₁,h₂⟩,hx⟩ :=
    (hs.and ((eventually_lt_nhds hz).filter_mono nhdsWithin_le_nhds)).exists
  subst x
  refine ⟨v,hv,μ,θ,hμ,hx,hm,hw,hθ,h₁,?_⟩
  intro M k hd hk
  obtain ⟨G,hg,Y,hY,hv₀,hr,hc,z,δ,hδ,hδ',hu,h₃⟩ := h₂ M k hd hk
  refine ⟨G,hg,Y,hY,hv₀,hr,hc,z,δ,hδ,hδ',hu,?_⟩
  filter_upwards [h₃] with ℓ h
  obtain ⟨L₀,hH⟩ := h
  refine ⟨L₀,?_⟩
  filter_upwards [hH] with H hh b hb
  exact ArmedSchedule.at_multiples (hh b hb) hw₀ hk₀ hf P hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
