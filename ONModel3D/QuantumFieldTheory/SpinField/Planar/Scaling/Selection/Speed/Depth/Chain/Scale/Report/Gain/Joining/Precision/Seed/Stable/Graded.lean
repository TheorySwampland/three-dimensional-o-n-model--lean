module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Flexible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.RigidHeight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ClearBook
import Mathlib.Tactic.NormNum

/-! Prescribe the physical cubic basis first. The high panel must
allow both a single small facing leg and an aligned placement scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology

namespace Bare.Rooted.Stable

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

open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p₀ : RealTest} {L : ℝ}

theorem Generates.graded (h : Generates Q Δ σ sp P₀ ρ T₁ hε aux)
    {r : ℕ} (y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : p₀ ≠ 0)
    (hw : Equator.Rigid.Measured ν S p₀) (hQ : Q ∈ clusterLaws ν S p₀)
    (hσ : 0 < σ) (hp : 3 ≤ p) (hL : 4096 ≤ L) (hw₀ : 0 < w)
    (hu : 1/3 ≤ u) (hu' : u < 1/2) (hi : P₀.inner < u) (ho : P₀.outer < u)
    (hη : η.val ≤ 1/10) :
    let a := Mobius.Table.unit/4
    let b := Mobius.Table.unit/2
    let β := (3:ℕ)^w
    ∃ d > p, ∃ P : ℝ, d < P ∧
    ∃ (_ : FiniteDimensional ℝ (low Q Δ P)) (n l : ℕ)
      (e : OrthonormalBasis (Fin n) ℝ (low Q Δ P))
      (q : OrthonormalBasis (Fin l) ℝ (sector sp.system sp.orthogonal P))
      (c : Fin n → Label a b →₀ ℝ), Experiment.Price.freeBook sp e c ∧ ∀ᶠ j : ℕ in atTop,
      ∃ (v : Fin n → Mobius.Table.Outside →₀ ℝ)
        (t : Grade.Template sp e q y a b L β j c v (((β:ℝ)^j)^d / ((β:ℝ)^j)^3))
        (X : Supply (Fin n) Q Δ p d u η),
        t.spacious ∧ (∃ k, X.F.ends.unit.val = (Slot.scale X.F k).val) ∧
        Experiment.Price.Embedded sp X ∧
        Nonempty (Calibration.High.Reprice.Transport t.result.valid t.result.bound t.gain X) ∧
        X.F.period = (3:ℝ)^w ∧ X.F.long = j ∧ X.F.protect = L ∧
        X.F.ends = t.book.ends ∧ Flow.Mark.Orbit.Invariant t.book ℝ ∧
        Flexible X w σ sp P₀ ρ T₁ hε aux := by
  intro a b β
  have hβ : 1 < β := one_lt_pow₀ (by decide : 1 < (3:ℕ)) hw₀.ne'
  have ha : 0 < a := by unfold a Mobius.Table.unit; norm_num
  have hab : a < b := by unfold a b Mobius.Table.unit; norm_num
  obtain ⟨d,hd,P,hP,hfin,n,l,e,q,c,hfree,hc⟩ := Calibration.High.Reprice.rigid_height sp y
    hν hS hf hw hQ hp hL hβ ha hab le_rfl hu hu' hη
  refine ⟨d,hd,P,hP,hfin,n,l,e,q,c,hfree,?_⟩
  filter_upwards [hc] with j hj
  obtain ⟨v,t,X,hsp,hunit,hfixed,⟨z⟩⟩ := hj
  have hper : X.F.period = (3:ℝ)^w := by
    rw [z.period,t.period]
    unfold β
    rw [Nat.cast_pow,Nat.cast_ofNat]
  have he := z.ends.trans t.book_ends
  exact ⟨v,t,X,hsp,hunit,hfixed,⟨z⟩,hper,z.long.trans t.long,z.protect.trans t.protect,he,
    t.invariant,h.flexible X hσ hper hi ho he t.invariant⟩

end Bare.Rooted.Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
