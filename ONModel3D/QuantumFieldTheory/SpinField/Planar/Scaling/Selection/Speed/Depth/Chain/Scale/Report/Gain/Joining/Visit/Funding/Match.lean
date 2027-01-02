module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit.Token
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Guard.Agreement

/-! An observation on the protected frame and a raw reading on the thin frame have the same dual at the same physical kernel and exponent. -/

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

open Critical.Interaction (Kernel)

variable {b : Table.Map X.F.Tone} {x : Table.Map t.frame.Tone}
    {K : Kernel 2} {δ : ℝ}

variable {t}

theorem Token.agree_weak {F : Frame κ} {o : F.Tables} {a' : Grade.Gain F o}
    {b' : Mark.Book κ} {C A : ℝ} (e₀ : Token t X b x K δ)
    (p₀ : Grade.Raw a' b' μ C A Δ) (he : F.ends = t.frame.ends)
    (hk : p₀.K = K) (hδ : p₀.δ = δ) :
    e₀.stamp.L = p₀.L ∧ e₀.stamp.D = p₀.D := by
  have h : p₀.L = Grade.law K δ := by rw [Grade.Raw.L,hk,hδ]
  refine ⟨e₀.kernel.trans h.symm,?_⟩
  have hi : Function.Injective (Mark.gram F p₀.L) :=
    LinearMap.injective_iff_surjective.mpr fun z => ⟨p₀.D z,p₀.right z⟩
  apply LinearMap.ext
  intro z
  apply hi
  rw [show Mark.gram F p₀.L (p₀.D z) = z from p₀.right z,
    Grade.Raw.gram_ends he,h,e₀.dual]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
