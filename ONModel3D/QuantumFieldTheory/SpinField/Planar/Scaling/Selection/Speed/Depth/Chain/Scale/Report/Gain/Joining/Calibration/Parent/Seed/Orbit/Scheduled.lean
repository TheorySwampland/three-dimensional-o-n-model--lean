module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Certified

/-! Use the support and Fourier expansion of the selected spin experiment to fix a single
margin and the same correction scale through the full depth schedule. -/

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

def ScheduleAt (w : ℕ) (σ : ℝ) (P₀ : Stationary.Support ψ f g D)
    (ρ : Group3 →* Equiv.Perm A) (T₁ : Reader (A × Tag.Bits)) {ε₁ : ℝ}
    (hε : 0 < ε₁) (aux : ℕ → Prop) (v : ℝ) {μ θ : Wide}
    (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10) : Prop :=
    ∀ M k : ℕ, (M:ℝ)+4 < d → 0 < k →
    ∃ (G : Initial.Layout X.F u P₀.inner) (hg : Supply.Gap σ Q Δ d)
      (Y : ℝ → A × Tag.Bits → Mass X.F u),
      AnalyticAt ℝ Y Δ ∧ (∀ z, ∑ a, Y z a = Report.vacuum X.F u θ) ∧
      (∀ z, |z-Δ| ≤ σ → Represents G θ z (Y z) T₁) ∧
      (∀ z, |z-Δ| ≤ σ → Initial.Moving.Certified G θ z (Y z) T₁) ∧
      ∃ z : ℝ, ∃ δ > (0:ℝ), δ ≤ 1/10 ∧ u + (1/2+δ) < 1 ∧
      ∀ᶠ ℓ in atTop, ∃ L₀ : Length X.F u (scale X.F ℓ).val δ,
      ∀ᶠ H in atTop, ∀ b₀ > (1:ℝ),
        ArmedSchedule t J hw hθ hg (Initial.Orbit.project (bits ρ) (Y Δ)) ρ hε
          M w k ℓ H δ z v P₀.outer b₀ L₀
          (fun m => Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D)
          (fun m => Chain.Lookup.interior ψ f g m ((width m:ℝ)^Δ) D) aux

def ArmedScheduled (w : ℕ) (σ : ℝ) (P₀ : Stationary.Support ψ f g D)
    (ρ : Group3 →* Equiv.Perm A) (T₁ : Reader (A × Tag.Bits)) {ε₁ : ℝ}
    (hε : 0 < ε₁) (aux : ℕ → Prop) : Prop :=
  ∃ v ∈ Set.Ioo P₀.outer u,
  ∀ᶠ x in 𝓝[>] (0:ℝ), ∃ μ θ : Wide, 0 < μ.val ∧ μ.val = x/2 ∧ θ.val = x ∧
    ∃ (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10), Placement.loss X.F θ.val ≤ σ ∧
    ScheduleAt t J w σ P₀ ρ T₁ hε aux v hw hθ

variable [Nonempty A] {P₀ : Stationary.Support ψ f g D}
    {ρ : Group3 →* Equiv.Perm A} {T₁ : Reader (A × Tag.Bits)}
    {hε : 0 < ε} {aux : ℕ → Prop}

theorem armed_scheduled (hp : X.F.period = (3:ℝ)^w) (hs : Δ+4*σ < 3/2) (ho : P₀.outer < u)
    (hK : ∀ m, aux m → Compatible (bits ρ)
      (Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D))
    (h : CertifiedScheduled t J w σ P₀ ρ T₁ hε aux) : ArmedScheduled t J w σ P₀ ρ T₁ hε aux := by
  obtain ⟨v,hv,hv'⟩ := exists_between ho
  refine ⟨v,⟨hv,hv'⟩,?_⟩
  filter_upwards [h] with x hx
  obtain ⟨μ,θ,hm,hm',ht,hw,hθ,hl,hx'⟩ := hx
  refine ⟨μ,θ,hm,hm',ht,hw,hθ,hl,?_⟩
  intro M k hd hk
  obtain ⟨G,hg,Y,hY,hvac,hr,hmov,z,δ,hδ,hδ',hu,hp'⟩ := hx' M k hd hk
  have hμ : Placement.loss X.F μ.val ≤ σ := by
    rw [Placement.loss,hm',div_mul_eq_mul_div,← ht]
    change Placement.loss X.F θ.val / 2 ≤ σ
    linarith only [hl,hg.positive]
  refine ⟨G,hg,Y,hY,hvac,hr,hmov,z,δ,hδ,hδ',hu,?_⟩
  filter_upwards [hp',eventually_ge_atTop 1] with ℓ hℓ h₁
  let L₀ := Parent.length X.h h₁ rfl hδ (by linarith only [hu])
  refine ⟨L₀,?_⟩
  filter_upwards [hℓ] with H hH b₀ hb
  exact armed_schedule t J hw hθ hg hp L₀ hd hs hμ P₀.outer_mem.1.le hv hv' P₀.positive
    (fun m => P₀.expansion m Δ) hK (hH b₀ hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
