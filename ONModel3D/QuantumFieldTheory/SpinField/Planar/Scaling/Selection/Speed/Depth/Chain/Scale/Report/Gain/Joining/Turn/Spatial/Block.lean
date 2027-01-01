module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.RealBlock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Observation

/-! Rebuild the realized finite block on the same stationary branch with one covariant price and graph for all rotated low coordinates. -/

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
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Period.Magnetic.Report (Step Replacement)
open Letter.Period.Magnetic.Initial
open Speed.Depth.Chain.Lookup.Symmetry

variable {A : Type} [Fintype A] {m a j i k ℓ n M : ℕ} {H δ C T σ D ε P₁ : ℝ}

def OrbitBlock (Z₀ : A → Mass X.F u) (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    (R : Replacement X.F u Δ σ) (mark : Fin 2 → A → ℝ) (ρ : Group3 →* Equiv.Perm A)
    (Y : A → Mass X.F u) (hσ : 0 < σ) (hε : 0 < ε) (hT : 0 < T) (l₀ b₀ : ℝ)
    (g : Cluster.Scheme X.F u (scale X.F ℓ).val H δ m a)
    (j i n : ℕ) (C D cost : ℝ) (K : Reference.Channel (width m) A) (hi : Meet.Mixing.Interior K) :
    Prop :=
  let X₀ := X.atWidth μ (hw.le.trans hθ)
  ∃ (Θ : Type) (_ : Fintype Θ) (S : Step X.F u Δ σ m A Θ),
    S.η = θ ∧ S.mark = mark ∧ S.r = l₀ ∧ S.clearance = b₀ ∧ S.op = R ∧
    S.weights.Realizes K mark l₀ ∧ Calibration.Symmetry.Spatial.Rotates ρ S.weights ∧
    ∃ U : Table.Map X.F.Tone → A → Mass X.F u, S.Branch (Orbit.project ρ) Y U ∧
      Calibration.Stationary.Attracts S (Orbit.project ρ) Y U ∧
      Calibration.Stationary.Stable S (Orbit.project ρ) Y Z₀ U ∧
      ∃ hy : ‖U R.base‖ ≤ T, ∃ ht : ε ≤ |R.scalar mark R.base (U R.base)|,
        ∃ z : Menu.Column X₀ (Menu.fixed R mark hσ hε hT (U R.base) hy ht)
          (X₀.atWidth θ hθ).h hw.le (scale X.F ℓ).val m j i 0 (a+n+ℓ-i) C cost,
        let K₀ := Meet.Terminal.rule hi 0
        Turn.Equivariant sp X₀ z ρ ∧
        Experiment.Price.Lifted sp X₀ _ _ hw.le z ∧
        Prepared X₀ z g n D hw K₀ U ∧ Priced X₀ z g n D hw K₀ U ∧
        ∀ x : ℝ → Table.Map t.frame.Tone,
          x 0 = t.frame.slice t.gain.sheet η.width → AnalyticAt ℝ x 0 →
        ∀ v : ℝ → Fin r → ℝ, AnalyticAt ℝ v 0 →
        let x₀ := t.frame.widen η.val μ.val ∘ (t.gain.down ∘ x)
        let y₀ := X.F.widen η.val μ.val ∘ (J.move ∘ x)
        ∃ f : ℝ → Coefficients.Values X.F,
          PeriodReadout t.result.solution (t.room X.h.lower X.h.upper hθ)
            (t.placement u X.h.lower) (Grade.Fixed.spread sp e q) X.F X.o t.gain.a
            (t.frame.widen μ.val θ.val ∘ x₀) (X.F.widen μ.val θ.val ∘ y₀) v f ∧
          Driven X₀ z g n D hw K₀ U t.gain.one y₀ f

open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (bits)
open Letter.Packet.Field.Symmetry (Compatible)
open Experiment
variable {ρ : Group3 →* Equiv.Perm A} {l₀ b₀ cost : ℝ}
    {Y : A × Tag.Bits → Mass X.F u} {hε : 0 < ε} {hT : 0 < T}
    {K : Reference.Channel (width m) (A × Tag.Bits)} {hi : Meet.Mixing.Interior K}
    {g : Cluster.Scheme X.F u (scale X.F ℓ).val H δ m a}
    {j₀ i₀ : ℕ} {C₀ D₀ cost₀ : ℝ}

local notation "W" => A × Tag.Bits
local notation "R₀" => X.F.ratio.val

theorem orbit_block (he : η.val ≤ μ.val) (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    (hg : Supply.Gap σ Q Δ d) (a₀ : ℝ)
    (w : Lag.Collar X.F u (scale X.F ℓ).val ((scale X.F ℓ).val*δ/10) a)
    (hD : Euclidean.BlockDepth (X.atWidth μ (hw.le.trans hθ)) w M m n C P₁ D) :
    let X₀ := X.atWidth μ (hw.le.trans hθ)
    let V := X₀.atWidth θ hθ
    let R := V.replacement hg sp k
    let Z := Letter.Period.Magnetic.Recovery.Local.Start.initial V.h X₀.c a₀ Δ
    (∀ (U : W → Mass X.F u) (hy : ‖U‖ ≤ T) (ht : ε ≤ |R.scalar Tag.mark R.base U|),
        let y := Menu.fixed R Tag.mark hg.positive hε hT U hy ht
        Turn.Spins θ (y.vector j i 0 (a+n+ℓ-i)) →
        ∃ z : Menu.Column X₀ y V.h hw.le (scale X.F ℓ).val m j i 0 (a+n+ℓ-i) C cost,
          Turn.Equivariant sp X₀ z (bits ρ) ∧ Price.Lifted sp X₀ y V.h hw.le z) →
    Spatial.Observed X₀ Z R Tag.mark (bits ρ) Y hw hθ hg.positive hε hT l₀ b₀ g j₀ i₀ n
      C₀ D₀ cost₀ K hi →
    OrbitBlock t J Z hw hθ R Tag.mark (bits ρ) Y hg.positive hε hT l₀ b₀ g j i n
      C D cost K hi := by
  intro X₀ V R Z hmenu h
  obtain ⟨Θ,inst,S,hη,hm,hr,hb₀,ho,hk₀,hrot,U,hz,ha,hst,hy,ht,_⟩ := h
  have hcolor := Turn.Draw.base_colors t J hθ hg a₀ hη hm ho hz hst hrot
    hε hT hy ht j i (a+n+ℓ-i)
  obtain ⟨z,hex,hlift⟩ := hmenu (U R.base) hy ht hcolor
  have h₀ : S.op.base = X.F.slice X.o θ.width := by rw [ho]; rfl
  have hp := Bare.Rooted.prepared X₀ z g w hD hw hz hη h₀ (Meet.Terminal.rule hi 0)
  have hc := Bare.Rooted.priced X₀ z g w hD hw hz hη h₀ (Meet.Terminal.rule hi 0)
  refine ⟨Θ,inst,S,hη,hm,hr,hb₀,ho,hk₀,hrot,U,hz,ha,hst,hy,ht,z,hex,hlift,hp,hc,?_⟩
  intro x h₀ hx v hv
  exact template_trial t J he hw hθ z g hc h₀ hx hv

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
