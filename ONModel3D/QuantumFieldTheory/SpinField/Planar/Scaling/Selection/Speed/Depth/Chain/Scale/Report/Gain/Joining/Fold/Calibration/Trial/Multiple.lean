module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Ternary

/-! Keep the armed block, the auxiliary evidence and the exact integer relation between both periodic widths on the same enlarged level. -/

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
open Gain.Ladder (tri width_tri)
open Precision.Seed.Bare.Rooted (ternary_level)

variable {A : Type} [Fintype A] {σ ε : ℝ} {w M k ℓ : ℕ}

open Precision.Seed.Bare.Rooted.Stable
open Letter.Packet.Field.Symmetry (Compatible)

variable {δ H T : ℝ} {m a : ℕ}


variable {t J}

theorem ArmedSchedule.at_multiples {hw : μ.val < θ.val} {hθ : θ.val ≤ 1/10}
    {hg : Supply.Gap σ Q Δ d}
    {Y : (A × Tag.Bits) → Mass X.F u} {ρ : Group3 →* Equiv.Perm A} {hε : 0 < ε}
    {a₀ v l₀ b₀ : ℝ} {L₀ : Length X.F u (scale X.F ℓ).val δ}
    {K : ∀ m, Reference.Channel (width m) (A × Tag.Bits)}
    {hi : ∀ m, Meet.Mixing.Interior (K m)} {aux : ℕ → Prop} {j₀ k₀ : ℕ}
    (hs : ArmedSchedule t J hw hθ hg Y ρ hε M w k ℓ H δ a₀ v l₀ b₀ L₀ K hi aux)
    (hw₀ : w = j₀*k₀) (hk₀ : 0 < k₀) (hf : X.F.period = (width (tri w) : ℝ))
    (P : ℕ → Prop) (hp : ∀ᶠ j in atTop, P j) :
    ArmedSchedule t J hw hθ hg Y ρ hε M w k ℓ H δ a₀ v l₀ b₀ L₀ K hi
      (fun m => aux m ∧ ∃ j > (0:ℕ), m = tri (j₀*j) ∧ P j ∧
        ∃ i > (0:ℕ), width m = (3^w)^i) := by
  let X₀ := X.atWidth μ (hw.le.trans hθ)
  have hper : X₀.F.period = (3:ℝ)^w := by
    rw [width_tri,Nat.cast_pow,Nat.cast_ofNat] at hf
    exact hf
  have hl := Nat.pos_of_ne_zero X₀.F.long_pos
  obtain ⟨T,hT,j,i,C,hC,f,h⟩ := hs
  refine ⟨T,hT,j,i,C,hC,f,?_⟩
  filter_upwards [h] with a ha
  obtain ⟨z,P₁,D,hn⟩ := ha
  have ht : Tendsto (fun n => k₀*(X₀.F.long*(a+n))) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_add_left n a).trans
      ((Nat.le_mul_of_pos_left _ hl).trans (Nat.le_mul_of_pos_left _ hk₀))) tendsto_id
  refine ⟨z,P₁,D,?_⟩
  filter_upwards [hn,ht.eventually hp,eventually_gt_atTop 0] with n hn hp' hn'
  obtain ⟨g,hd,hr,hb,hi',hc,hu,hg'⟩ := hn
  have hx : 0 < a+n := by omega
  have he := ternary_level X₀ hper hx
  refine ⟨g,hd,hr,hb,hi',hc,⟨hu,_,Nat.mul_pos hk₀ (Nat.mul_pos hl hx),?_,hp',
    _,Nat.mul_pos hl hx,?_⟩,hg'⟩
  · exact he.trans (by rw [hw₀,Nat.mul_assoc])
  change width (level X₀ (tri w) (a+n)) = _
  rw [he,width_tri,pow_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
