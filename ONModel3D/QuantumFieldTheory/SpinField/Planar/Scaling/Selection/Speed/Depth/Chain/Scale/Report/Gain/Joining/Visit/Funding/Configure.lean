module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Quote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Run
import Mathlib.Tactic.Linarith

/-! Place the chosen widths below both the quotation and the original reading. The selected high level is a positive power of the earlier physical period. -/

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

theorem Display.configure (q : Quote sp)
    (hs : ArmedScheduled B.t B.J w σ P₀ ρ T₁ hε aux)
    {a k₀ : ℕ} (hw : w = a*k₀) (hk : 0 < k₀)
    (P : ℕ → Prop) (hp : ∀ᶠ j in atTop, P j) {η : Wide} (hη : 0 < η.val) :
    ∃ j > (0:ℕ), P j ∧ aux (tri (a*j)) ∧
    ∃ (R : Register B T₁ σ P₀.inner P₀.outer) (Z : Block R (tri (a*j))),
      R.θ.val < η.val ∧ R.θ.val < (B.bid q).width.val ∧
      M ≤ R.ℓ ∧ 1 ≤ R.H ∧ M ≤ Z.a ∧ M ≤ Z.n ∧
      (∃ l > (0:ℕ), width (tri (a*j)) = (3^w)^l) ∧
      Z.armed ρ hε (Chain.Lookup.interior ψ f g (tri (a*j)) ((width (tri (a*j)):ℝ)^Δ) D) := by
  let ζ : Wide := ⟨min η.val (B.bid q).width.val,le_min η.nonneg (B.bid q).positive.le,
    (min_le_left ..).trans η.le_one⟩
  have hz : 0 < ζ.val := lt_min hη (B.bid q).positive
  obtain ⟨v,hv,μ,θ,hμ,hθ,hh,hlt,hs₀,hl,ha⟩ :=
    hs.run hw hk B.period P hp hz
  obtain ⟨R,m,Z,_,he,_,_,hL,hH,hA,hN,⟨haux,j,hj,hm,hp',hpow⟩,harmed⟩ :=
    B.pick ha hv hμ hh hl (show 0 < (1:ℕ) by decide) M 1 one_lt_two
  subst m
  have hsmall : R.θ.val < min η.val (B.bid q).width.val := by rw [he]; exact hθ
  exact ⟨j,hj,hp',haux,R,Z,(lt_min_iff.mp hsmall).1,(lt_min_iff.mp hsmall).2,
    hL,hH,hA,hN,hpow,harmed⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
