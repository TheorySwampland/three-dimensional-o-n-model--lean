module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Schedule

/-! Select the same interior rule and correction on every sufficiently large sampled level. -/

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
open Letter.Packet.Field.Symmetry (Compatible)

variable {δ H T : ℝ} {m a : ℕ}

local notation "Λ" => (A × Tag.Bits)

def ArmedBlock (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10) (hg : Supply.Gap σ Q Δ d)
    (Y : Λ → Mass X.F u) (ρ : Group3 →* Equiv.Perm A) (hε : 0 < ε) (hT : 0 < T)
    (k M : ℕ) (a₀ v l₀ b₀ : ℝ) (L₀ : Length X.F u (scale X.F ℓ).val δ)
    (g : Cluster.Scheme X.F u (scale X.F ℓ).val H δ m a)
    (j i n : ℕ) (C D cost : ℝ) (K : Reference.Channel (width m) Λ) (hi : Meet.Mixing.Interior K) :
    Prop :=
  let X₀ := X.atWidth μ (hw.le.trans hθ)
  let V := X₀.atWidth θ hθ
  let R := V.replacement hg sp k
  let Z := Letter.Period.Magnetic.Recovery.Local.Start.initial V.h X₀.c a₀ Δ
  OrbitBlock t J Z hw hθ R Tag.mark (bits ρ) Y hg.positive hε hT l₀ b₀ g j i n C D cost K hi ∧
    Armed X₀ sp hw hθ hg k M ρ Y a₀ ε T v L₀ hi

def ArmedSchedule (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10) (hg : Supply.Gap σ Q Δ d)
    (Y : Λ → Mass X.F u) (ρ : Group3 →* Equiv.Perm A) (hε : 0 < ε)
    (M w k ℓ : ℕ) (H δ a₀ v l₀ b₀ : ℝ) (L₀ : Length X.F u (scale X.F ℓ).val δ)
    (K : ∀ m, Reference.Channel (width m) Λ)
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
        aux m ∧ ArmedBlock t J hw hθ hg Y ρ hε (one_pos.trans_le hT) k M a₀ v l₀ b₀ L₀ g
          j i n C D (f (a+n)) (K m) (hi m)

variable [Nonempty A] {ρ : Group3 →* Equiv.Perm A} {a₀ v l₀ b₀ C₀ : ℝ}
    {Y : A × Tag.Bits → Mass X.F u} {hε : 0 < ε}
    {K : ∀ m, Reference.Channel (width m) (A × Tag.Bits)}
    {hi : ∀ m, Meet.Mixing.Interior (K m)} {aux : ℕ → Prop}

theorem armed_schedule (hw : μ.val < θ.val) (hθ : θ.val ≤ 1/10) (hg : Supply.Gap σ Q Δ d)
    (hp : X.F.period = (3:ℝ)^w) (L₀ : Length X.F u (scale X.F ℓ).val δ)
    (hd : (M:ℝ)+4 < d) (hs : Δ+4*σ < 3/2) (hη : Placement.loss X.F μ.val ≤ σ)
    (hr : 0 ≤ l₀) (hrt : l₀ < v) (ht : v < u) (hC : 0 < C₀)
    (he : ∀ m, Expansion (K m) Tag.mark Δ C₀ l₀)
    (hK : ∀ m, aux m → Compatible (bits ρ) (K m)) :
    let X₀ := X.atWidth μ (hw.le.trans hθ)
    let V := X₀.atWidth θ hθ
    let R := V.replacement hg sp k
    let Z := Letter.Period.Magnetic.Recovery.Local.Start.initial V.h X₀.c a₀ Δ
    OrbitSchedule t J Z hw hθ M w ℓ H δ R ρ Y hg.positive hε l₀ b₀ K hi aux →
    ArmedSchedule t J hw hθ hg Y ρ hε M w k ℓ H δ a₀ v l₀ b₀ L₀ K hi aux := by
  intro X₀ V R Z h
  obtain ⟨T,hT,j,i,C,hC₁,f,hf⟩ := h
  have h₁ := arm t J (Y := Y) hw hθ hg hp L₀ hd hs hη hr hrt ht hC hε
    (one_pos.trans_le hT) k a₀ ρ
  refine ⟨T,hT,j,i,C,hC₁,f,?_⟩
  filter_upwards [hf] with a ha
  obtain ⟨z,P₁,D,hz⟩ := ha
  refine ⟨z,P₁,D,?_⟩
  have ht' : Tendsto (fun n : ℕ => a+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n a) tendsto_id
  filter_upwards [hz,ht'.eventually h₁] with n hn h₂
  obtain ⟨g,hD,hR,hr',hi',ht'',haux,ho⟩ := hn
  exact ⟨g,hD,hR,hr',hi',ht'',haux,ho,h₂ _ (hi _) (he _) (hK _ haux)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
