module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.TemplateBlock

/-! Keep both initial graphs on every scheduled layer and strengthen its measured evidence in place. -/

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

variable (Z₀ : A × Tag.Bits → Mass X.F u)

def Schedule (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10) (M w ℓ : ℕ) (H δ : ℝ)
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
        Euclidean.BlockDepth X₀ z M m n C P₁ D ∧
        Acceleration.rate (B^(a+n)) D d ∈ Set.Ioo (0:ℝ) (((width m:ℝ)^(M+1))⁻¹) ∧
        i < a+n+ℓ ∧ d₁/(width m:ℝ) * B^(a+n+ℓ-i) = (scale X.F i).val ∧
        aux m ∧ TemplateBlock t J Z₀ hw hθ R Tag.mark (bits ρ) Y hσ hε (one_pos.trans_le hT)
          l₀ b₀ g j i n C D (f (a+n)) (K m) (hi m)

theorem template_schedule (he : η.val ≤ μ.val) (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10)
    {H δ l₀ b₀ : ℝ} {R : Replacement X.F u Δ σ} {ρ : Group3 →* Equiv.Perm A}
    {Y : A × Tag.Bits → Mass X.F u} {hσ : 0 < σ} {hε : 0 < ε}
    {K : ∀ m, Reference.Channel (width m) (A × Tag.Bits)}
    {hi : ∀ m, Meet.Mixing.Interior (K m)} {aux : ℕ → Prop}
    (hb : R.base = X.F.slice X.o θ.width)
    (hs : Sensed (X.atWidth μ (hw.le.trans hθ)) Z₀ M w ℓ H δ R ρ Y hw hθ hσ hε l₀ b₀ K hi aux) :
    Schedule t J Z₀ hw hθ M w ℓ H δ R ρ Y hσ hε l₀ b₀ K hi aux := by
  obtain ⟨T,hT,j,i,C,hC,f,hf⟩ := hs
  refine ⟨T,hT,j,i,C,hC,f,?_⟩
  filter_upwards [hf] with a ha
  obtain ⟨z,P₁,D,hn⟩ := ha
  refine ⟨z,P₁,D,?_⟩
  filter_upwards [hn] with n h
  obtain ⟨g,hd,hr,hi',ht,h₀,h₁⟩ := h
  exact ⟨g,hd,hr,hi',ht,h₀,template_block t J Z₀ he hw hθ z hd hb h₁⟩

variable {t J Z₀}

theorem Schedule.augment {hw : μ.val < θ.val} {hθ : θ.val ≤ 1/10}
    {H δ l₀ b₀ : ℝ} {R : Replacement X.F u Δ σ} {ρ : Group3 →* Equiv.Perm A}
    {Y : A × Tag.Bits → Mass X.F u} {hσ : 0 < σ} {hε : 0 < ε}
    {K : ∀ m, Reference.Channel (width m) (A × Tag.Bits)}
    {hi : ∀ m, Meet.Mixing.Interior (K m)} {aux : ℕ → Prop}
    (hs : Schedule t J Z₀ hw hθ M w ℓ H δ R ρ Y hσ hε l₀ b₀ K hi aux)
    (p : ℕ → Prop) (hp : ∀ m, aux m → p m) :
    Schedule t J Z₀ hw hθ M w ℓ H δ R ρ Y hσ hε l₀ b₀ K hi (fun m => aux m ∧ p m) := by
  obtain ⟨T,hT,j,i,C,hC,f,hf⟩ := hs
  refine ⟨T,hT,j,i,C,hC,f,?_⟩
  filter_upwards [hf] with a ha
  obtain ⟨z,P₁,D,hn⟩ := ha
  refine ⟨z,P₁,D,?_⟩
  filter_upwards [hn] with n h
  obtain ⟨g,hd,hr,hi',ht,h₀,h₁⟩ := h
  exact ⟨g,hd,hr,hi',ht,⟨h₀,hp _ h₀⟩,h₁⟩

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
