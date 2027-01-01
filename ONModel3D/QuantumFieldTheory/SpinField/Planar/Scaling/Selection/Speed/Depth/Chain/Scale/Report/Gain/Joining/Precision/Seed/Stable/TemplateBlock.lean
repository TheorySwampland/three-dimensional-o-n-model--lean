module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Observed

/-! Use one physical branch for the two starts, compensated prices and period response. -/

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

variable (Z₀ : A → Mass X.F u)

def TemplateBlock (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    (R : Replacement X.F u Δ σ) (mark : Fin 2 → A → ℝ) (ρ : Group3 →* Equiv.Perm A)
    (Y : A → Mass X.F u) (hσ : 0 < σ) (hε : 0 < ε) (hT : 0 < T) (l₀ b₀ : ℝ)
    (g : Cluster.Scheme X.F u (scale X.F ℓ).val H δ m a)
    (j i n : ℕ) (C D cost : ℝ) (K : Reference.Channel (width m) A) (hi : Meet.Mixing.Interior K) :
    Prop :=
  let X₀ := X.atWidth μ (hw.le.trans hθ)
  ∃ (Θ : Type) (_ : Fintype Θ) (S : Step X.F u Δ σ m A Θ),
    S.η = θ ∧ S.mark = mark ∧ S.r = l₀ ∧ S.clearance = b₀ ∧ S.op = R ∧
    S.weights.Realizes K mark l₀ ∧
    ∃ U : Table.Map X.F.Tone → A → Mass X.F u, S.Branch (Orbit.project ρ) Y U ∧
      Calibration.Stationary.Attracts S (Orbit.project ρ) Y U ∧
      Calibration.Stationary.Stable S (Orbit.project ρ) Y Z₀ U ∧
      ∃ hy : ‖U R.base‖ ≤ T, ∃ ht : ε ≤ |R.scalar mark R.base (U R.base)|,
        ∃ z : Menu.Column X₀ (Menu.fixed R mark hσ hε hT (U R.base) hy ht)
          (X₀.atWidth θ hθ).h hw.le (scale X.F ℓ).val m j i 0 (a+n+ℓ-i) C cost,
        let K₀ := Meet.Terminal.rule hi 0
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

theorem template_block (he : η.val ≤ μ.val) (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    {R : Replacement X.F u Δ σ} {mark : Fin 2 → A → ℝ} {ρ : Group3 →* Equiv.Perm A}
    {Y : A → Mass X.F u} {hσ : 0 < σ} {hε : 0 < ε} {hT : 0 < T} {l₀ b₀ cost : ℝ}
    {g : Cluster.Scheme X.F u (scale X.F ℓ).val H δ m a}
    {K : Reference.Channel (width m) A} {hi : Meet.Mixing.Interior K}
    (w : Lag.Collar X.F u (scale X.F ℓ).val ((scale X.F ℓ).val*δ/10) a)
    (hd : Euclidean.BlockDepth (X.atWidth μ (hw.le.trans hθ)) w M m n C P₁ D)
    (hb : R.base = X.F.slice X.o θ.width)
    (h : Observed (X.atWidth μ (hw.le.trans hθ)) Z₀ R mark ρ Y hw hθ hσ hε hT
      l₀ b₀ g j i n C D cost K hi) :
    TemplateBlock t J Z₀ hw hθ R mark ρ Y hσ hε hT l₀ b₀ g j i n C D cost K hi := by
  obtain ⟨Θ,inst,S,hη,hm,hr,hb₀,ho,hk,U,hz,ha,hst,hy,ht,z,hp⟩ := h
  have hc := Bare.Rooted.priced (X.atWidth μ (hw.le.trans hθ)) z g w hd hw hz hη
    (by rw [ho,hb]; rfl) (Meet.Terminal.rule hi 0)
  refine ⟨Θ,inst,S,hη,hm,hr,hb₀,ho,hk,U,hz,ha,hst,hy,ht,z,hp,hc,?_⟩
  intro x h₀ hx v hv
  exact template_trial t J he hw hθ z g hc h₀ hx hv

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
