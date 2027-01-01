module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.RealSchedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Stationary
import Mathlib.Tactic.Linarith

/-! Select a common depth and inverse cost before bringing in each measured graph. The finite block keeps the same branch through projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Acceleration.Start.Local (Coefficients PeriodReadout)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Critical
open scoped Classical Topology

namespace Bare.Rooted.Stable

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
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Period.Magnetic.Report (Replacement)
open Letter.Period.Magnetic.Initial
open Speed.Depth.Chain.Lookup.Symmetry
open Gain.Ladder (tri)

variable {A : Type} [Fintype A] {σ ε : ℝ} {w M k ℓ : ℕ}

def OrbitSchedule (Z₀ : A × Tag.Bits → Mass X.F u) (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10) (M w ℓ : ℕ) (H δ : ℝ)
    (R : Replacement X.F u Δ σ) (ρ : Group3 →* Equiv.Perm A) (Y : A × Tag.Bits → Mass X.F u)
    (hσ : 0 < σ) (hε : 0 < ε) (l₀ b₀ : ℝ)
    (K : ∀ m, Reference.Channel (width m) (A × Tag.Bits))
    (hi : ∀ m, Meet.Mixing.Interior (K m)) (aux : ℕ → Prop) : Prop :=
  let X₀ := X.atWidth μ (hw.le.trans hθ)
  let d₁ := (scale X.F ℓ).val
  let B := X.F.ratio.val
  ∃ (T : ℝ) (hT : 1 ≤ T), ∃ j i, ∃ C ≥ (1:ℝ), ∃ f : ℕ → ℝ, ∀ᶠ a in atTop,
    ∃ z : Lag.Collar X.F u d₁ (d₁*δ/10) a, ∃ P₁ D, ∀ᶠ n in atTop,
      let m := level X₀ (tri w) (a+n)
      ∃ g : Cluster.Scheme X.F u d₁ H δ m a,
        Euclidean.BlockDepth X₀ z M m n C P₁ D ∧ Turn.Reserved X₀ z m n C P₁ D ∧
        Acceleration.rate (B^(a+n)) D d ∈ Set.Ioo (0:ℝ) (((width m:ℝ)^(M+1))⁻¹) ∧
        i < a+n+ℓ ∧ d₁/(width m:ℝ) * B^(a+n+ℓ-i) = (scale X.F i).val ∧
        aux m ∧ OrbitBlock t J Z₀ hw hθ R Tag.mark (bits ρ) Y hσ hε (one_pos.trans_le hT)
          l₀ b₀ g j i n C D (f (a+n)) (K m) (hi m)

open Letter.Packet.Field.Symmetry (Compatible)
open Experiment
variable {ρ : Group3 →* Equiv.Perm A} {l₀ b₀ H δ : ℝ}
    {Y : A × Tag.Bits → Mass X.F u} {hε : 0 < ε}
    {K : ∀ m, Reference.Channel (width m) (A × Tag.Bits)}
    {hi : ∀ m, Meet.Mixing.Interior (K m)} {aux : ℕ → Prop}

theorem orbit_schedule (hint : Price.Intertwined sp e X) (he : η.val ≤ μ.val) (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    (hfree : Price.freeBook sp e c₀) (hp : X.F.period = (3:ℝ)^w)
    (hr : (scale X.F ℓ).val ≤ 1/6) (hd : (M:ℝ)+4 < d)
    (hg : Supply.Gap σ Q Δ d) (a₀ : ℝ) :
    let X₀ := X.atWidth μ (hw.le.trans hθ)
    let V := X₀.atWidth θ hθ
    let R := V.replacement hg sp k
    let Z := Letter.Period.Magnetic.Recovery.Local.Start.initial V.h X₀.c a₀ Δ
    Spatial.Sensed X₀ Z M w ℓ H δ R ρ Y hw hθ hg.positive hε l₀ b₀ K hi aux →
    OrbitSchedule t J Z hw hθ M w ℓ H δ R ρ Y hg.positive hε l₀ b₀ K hi aux := by
  intro X₀ V R Z hh
  obtain ⟨T,hT,j₀,i₀,C₀,_,f₀,hf₀⟩ := hh
  have hβ : X₀.F.period = width (tri w) := by
    rw [Gain.Ladder.width_tri,Nat.cast_pow,Nat.cast_ofNat]
    exact hp
  have hd' : 3 ≤ d := by linarith only [hd,Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨j,i,C,hC,f,hf⟩ := Price.spatial_stationary sp e X₀ t (J.ends.trans t.book_ends)
    hint hd' hfree hβ hg k hw.le hθ hr ρ hε (one_pos.trans_le hT)
  refine ⟨T,hT,j,i,C,hC,f,?_⟩
  filter_upwards [hf₀] with a ha
  obtain ⟨z,P₀,D₀,hz⟩ := ha
  obtain ⟨P₁,D,h₁⟩ := Euclidean.reserve X₀ hd hβ z hC
  refine ⟨z,P₁,D,?_⟩
  have ht : Tendsto (fun n : ℕ => a+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n a) tendsto_id
  filter_upwards [hz,h₁,ht.eventually hf,eventually_gt_atTop 0] with n hn hD hx hn'
  obtain ⟨g,_,_,_,_,haux,ho⟩ := hn
  obtain ⟨hD,hR⟩ := hD
  have hl : 0 < a+n := by omega
  have hB := (level_eq X₀ hβ hl).symm
  refine ⟨g,hD,hR,?_,hx.1,Menu.scaling X₀ hβ hl hx.1.le,haux,
    orbit_block t J he hw hθ hg a₀ z hD hx.2 ho⟩
  rw [hD.width_eq]
  exact ⟨hD.budget.rate_pos,hD.budget.fast⟩

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
