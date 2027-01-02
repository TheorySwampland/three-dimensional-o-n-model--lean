module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Configure

/-! The original schedule is usable at a prescribed pair of widths. Passing to a multiple preserves both widths and the chosen channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology
open Precision.Seed.Bare.Rooted
open Precision.Seed.Bare.Rooted.Stable
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Gain.Ladder (tri width_tri)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 6144
open Letter.Period.Magnetic.Report (vacuum)
open Speed.Depth.Chain.Lookup.Symmetry


variable {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {p₀ : RealTest}
    {w r M : ℕ} {L U C₀ : ℝ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
variable {A : Type} [Fintype A] {T₁ : Reader (A × Tag.Bits)}
    {σ ε : ℝ} {hε : 0 < ε} {ρ : Group3 →* Equiv.Perm A}
    {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {P₀ : Calibration.Stationary.Support ψ f g D} {aux : ℕ → Prop}
    (B : Display hν S p₀ sp y M w L U C₀)


theorem Display.configure_at {v : ℝ} {μ θ : Wide} {hw : μ.val < θ.val} {hθ : θ.val ≤ 1/10}
    (hs : ScheduleAt B.t B.J w σ P₀ ρ T₁ hε aux v hw hθ)
    (hv : v ∈ Set.Ioo P₀.outer B.u) (hμ : 0 < μ.val) (hh : μ.val = θ.val/2)
    (hl : Placement.loss B.X.F θ.val ≤ σ)
    {a k₀ : ℕ} (he : w = a*k₀) (hk : 0 < k₀)
    (P : ℕ → Prop) (hp : ∀ᶠ j in atTop, P j) :
    ∃ j > (0:ℕ), P j ∧ aux (tri (a*j)) ∧
    ∃ (R : Register B T₁ σ P₀.inner P₀.outer) (Z : Block R (tri (a*j))),
      R.μ = μ ∧ R.θ = θ ∧ M ≤ R.ℓ ∧ 1 ≤ R.H ∧ M ≤ Z.a ∧ M ≤ Z.n ∧
      (∃ l > (0:ℕ), width (tri (a*j)) = (3^w)^l) ∧
      Z.armed ρ hε (Chain.Lookup.interior ψ f g (tri (a*j)) ((width (tri (a*j)):ℝ)^Δ) D) := by
  have hmul : ScheduleAt B.t B.J w σ P₀ ρ T₁ hε
      (fun m => aux m ∧ ∃ j > (0:ℕ), m = tri (a*j) ∧ P j ∧
        ∃ l > (0:ℕ), width m = (3^w)^l) v hw hθ := by
    intro N k hd hk'
    obtain ⟨G,hg,Y,hY,hv₀,hr,hc,z,δ,hδ,hδ',hu,h₃⟩ := hs N k hd hk'
    refine ⟨G,hg,Y,hY,hv₀,hr,hc,z,δ,hδ,hδ',hu,?_⟩
    filter_upwards [h₃] with ℓ h
    obtain ⟨L₀,hH⟩ := h
    refine ⟨L₀,?_⟩
    filter_upwards [hH] with H hh' b hb
    exact ArmedSchedule.at_multiples (hh' b hb) he hk B.period P hp
  obtain ⟨R,m,Z,h₁,h₂,_,_,hL,hH,hA,hN,⟨haux,j,hj,hm,hp',hpow⟩,harmed⟩ :=
    B.pick hmul hv hμ hh hl (show 0 < (1:ℕ) by decide) M 1 one_lt_two
  subst m
  exact ⟨j,hj,hp',haux,R,Z,h₁,h₂,hL,hH,hA,hN,hpow,harmed⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
