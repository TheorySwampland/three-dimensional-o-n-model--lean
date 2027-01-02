module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Scheduled
import Mathlib.Tactic.Linarith

/-! Schedule the certified law at a prescribed pair of widths before selecting the spatial scale. -/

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

variable [Nonempty A] {P₀ : Stationary.Support ψ f g D}
    {ρ : Group3 →* Equiv.Perm A} {T₁ : Reader (A × Tag.Bits)}
    {hε : 0 < ε} {aux : ℕ → Prop}

theorem schedule_exact (hint : Experiment.Price.Intertwined sp e X) (he : η.val = 0)
    (hfree : Experiment.Price.freeBook sp e c₀) (hp : X.F.period = (3:ℝ)^w)
    (hend : X.F.ends = t.book.ends) (hinv : Flow.Mark.Orbit.Invariant t.book ℝ)
    (hgen : Spatial.CertifiedGenerates Q Δ σ sp P₀ ρ T₁ hε aux)
    (hi : P₀.inner < u) (ho : P₀.outer < u) (hs : Δ+4*σ < 3/2)
    (hK : ∀ m, aux m → Compatible (bits ρ)
      (Chain.Lookup.channel ψ f g m ((width m:ℝ)^Δ) D))
    (extra : ℕ → Prop) (hmore : ∀ m, aux m → extra m)
    (hμ : 0 < μ.val) (hh : μ.val = θ.val/2) (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    (hl : Placement.loss X.F θ.val ≤ σ) :
    ∃ v ∈ Set.Ioo P₀.outer u, ScheduleAt t J w σ P₀ ρ T₁ hε (fun m => aux m ∧ extra m) v hw hθ := by
  obtain ⟨v,hv,hv'⟩ := exists_between ho
  refine ⟨v,⟨hv,hv'⟩,?_⟩
  intro M k hd hk
  let X₀ := X.atWidth μ (hw.le.trans hθ)
  obtain ⟨G,hg,Y,hY,hvac,hr,hmov,z,δ,hδ,hδ',hu,hp'⟩ :=
    hgen (θ := θ) (book := t.book) X₀ hp hd hk hi ho hend hinv hw hθ hl
  have hw₀ : Placement.loss X.F μ.val ≤ σ := by
    rw [Placement.loss,hh,div_mul_eq_mul_div]
    change Placement.loss X.F θ.val / 2 ≤ σ
    linarith only [hl,hg.positive]
  refine ⟨G,hg,Y,hY,hvac,hr,hmov,z,δ,hδ,hδ',hu,?_⟩
  filter_upwards [hp',Euclidean.scales X.F,eventually_ge_atTop 1] with ℓ hℓ hsmall h₁
  let L₀ := Parent.length X.h h₁ rfl hδ (by linarith only [hu])
  refine ⟨L₀,?_⟩
  filter_upwards [hℓ] with H hH b₀ hb
  refine armed_schedule t J hw hθ hg hp L₀ hd hs hw₀ P₀.outer_mem.1.le hv hv' P₀.positive
    (fun m => P₀.expansion m Δ) (fun m h => hK m h.1) ?_
  have hh := orbit_schedule t J hint (he.le.trans hμ.le) hw hθ hfree hp hsmall hd hg z (hH b₀ hb.le)
  obtain ⟨T,hT,j₀,i₀,C,hC,f₀,hf₀⟩ := hh
  refine ⟨T,hT,j₀,i₀,C,hC,f₀,?_⟩
  filter_upwards [hf₀] with a ha
  obtain ⟨z₀,P₁,D₁,hn⟩ := ha
  refine ⟨z₀,P₁,D₁,?_⟩
  filter_upwards [hn] with n hn'
  obtain ⟨g₀,hd',hR,hr',hi',ht',h₀,h₁⟩ := hn'
  exact ⟨g₀,hd',hR,hr',hi',ht',⟨h₀,hmore _ h₀⟩,h₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
