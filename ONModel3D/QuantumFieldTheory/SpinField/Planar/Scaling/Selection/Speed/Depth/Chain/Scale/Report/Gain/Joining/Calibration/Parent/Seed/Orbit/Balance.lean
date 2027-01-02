module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Token
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Raw.Value

/-! The signed color action kills odd moments and preserves the high table on the actual separated kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open High (Supply)
open High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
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

open Critical.Interaction (OrthogonalLaw Kernel)
open High.Interpret (Stamp)
open Spherical.Moment (Exchangeable)

variable {b : Table.Map X.F.Tone} {x : Table.Map t.frame.Tone}
    {K : Kernel 2} {δ : ℝ}

open Spherical.Moment (Signed)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Letter.Period.Magnetic.Short.Free (factor permute)
open Mark (word moment)

variable {t}

theorem Token.balanced (v : Token t X b x K δ) (hs : Signed K) : Mark.Balanced v.stamp.L := by
  rw [v.kernel]
  intro w _ hw
  have ht := Symmetry.Cube.Raw.word_sign (δ := δ) v.exchangeable hs halfTurn.2 w
  have hh : factor ℝ halfTurn.2 w = -1 := by
    have hg (i : Fin 2) : halfTurn.2.sign i = -1 := rfl
    simp only [factor,hg,map_neg,map_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      hw.neg_one_pow]
  have he : word ℝ (permute halfTurn.2 w) = word ℝ w := rfl
  rw [hh,neg_one_mul,moment,moment,he] at ht
  exact eq_zero_of_neg_eq ht.symm

theorem Token.real (v : Token t X b x K δ) (hs : Signed K) :
    X.RealLaw K δ v.stamp := by
  refine ⟨?_,v.similar,?_,?_,v.balanced hs,?_,?_⟩
  · rw [v.kernel]
    exact Grade.law_agrees K δ
  · rw [v.book]
    exact t.invariant
  · rw [v.kernel]
    exact Symmetry.Cube.Raw.law_keeps v.exchangeable hs
  · rw [v.kernel]
    exact Grade.law_center K δ _
  rw [v.kernel,← Real.rpow_neg X.F.ratio.property.le]
  exact Grade.Raw.law_dilates v.exchangeable v.conformal _

theorem Token.preserved (v : Token t X b x K δ) (hs : Signed K) : Width.Preserved X b := by
  refine Symmetry.Cube.Raw.preserves v.stamp ?_ ?_ v.kernel v.exchangeable v.conformal hs
  · rw [v.book]
    exact Symmetry.Cube.coherent t
  rw [v.book]
  exact t.invariant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
