module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Flexible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Height
import Mathlib.Tactic.NormNum

/-! The measured, repriced template retains its two averaged endpoints
and their joint symmetry. Its long exponent is arbitrary beyond a threshold
that is chosen before the graph widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology

namespace Bare.Rooted

variable {κ A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype A]
    {Q : FieldLaw 2} {Δ p d u σ ε : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} {w : ℕ} {book : Flow.Mark.Book κ}
    {ψ : RealTest} {i j n : ℕ} {f : Piece.Row i j → RealTest}
    {g : ↥(box n) → RealTest}
    {D : (Tag.Slot (Piece.Row i j) ↥(box n) → ℝ) → Law (A × Tag.Bits)}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {sp : Flow.Spectrum Q Δ} {P₀ : Calibration.Stationary.Support ψ f g D}
    {ρ : Group3 →* Equiv.Perm A} {T₁ : Reader (A × Tag.Bits)} {hε : 0 < ε}
    {aux : ℕ → Prop}

open Letter.Packet.Field.Annulus.Symmetry (fixedEigen fixedEigen_finite)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p₀ : RealTest} {L : ℝ}

theorem Generates.panels (h : Generates Q Δ σ sp P₀ ρ T₁ hε aux)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : p₀ ≠ 0)
    (hw : Equator.Rigid.Measured ν S p₀) (hQ : Q ∈ clusterLaws ν S p₀)
    (hσ : 0 < σ) (hp : 3 ≤ p) (hL : 4096 ≤ L) (hw₀ : 0 < w)
    (hu : 1/3 ≤ u) (hu' : u < 1/2) (hi : P₀.inner < u) (ho : P₀.outer < u) :
    let η₀ : Wide := ⟨0,le_rfl,zero_le_one⟩
    ∃ d > p, ∃ n : ℕ, ∀ᶠ j : ℕ in atTop,
      ∃ (X : Supply (Fin n) Q Δ p d u η₀) (B : Flow.Mark.Book (Fin n)),
        Nonempty (Fin n) ∧ X.F.period = (3:ℝ)^w ∧ X.F.long = j ∧ X.F.protect = L ∧
        X.F.ends = B.ends ∧ Flow.Mark.Orbit.Invariant B ℝ ∧
        Flexible X w σ sp P₀ ρ T₁ hε aux := by
  intro η₀
  have := fixedEigen_finite sp.system sp.orthogonal 3
  let y := stdOrthonormalBasis ℝ (fixedEigen sp.system sp.orthogonal 3)
  have hβ : 1 < (3:ℕ)^w := one_lt_pow₀ (by decide) hw₀.ne'
  have ha : 0 < Mobius.Table.unit/4 := by unfold Mobius.Table.unit; norm_num
  have hab : Mobius.Table.unit/4 < Mobius.Table.unit/2 := by unfold Mobius.Table.unit; norm_num
  have hη : η₀.val ≤ 1/10 := by change (0:ℝ) ≤ 1/10; norm_num
  obtain ⟨d,hd,P,_,hfin,n,l,e,q,c,hc⟩ := Calibration.High.Reprice.height sp y
    hν hS hf hw hQ hp hL hβ ha hab le_rfl hu hu' hη
  refine ⟨d,hd,n,?_⟩
  filter_upwards [hc] with j hj
  obtain ⟨v,t,X,⟨z⟩⟩ := hj
  have hper : X.F.period = (3:ℝ)^w := by
    rw [z.period,t.period,Nat.cast_pow,Nat.cast_ofNat]
  have he := z.ends.trans t.book_ends
  exact ⟨X,t.book,t.nonempty,hper,z.long.trans t.long,z.protect.trans t.protect,he,
    t.invariant,h.flexible X hσ hper hi ho he t.invariant⟩

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
