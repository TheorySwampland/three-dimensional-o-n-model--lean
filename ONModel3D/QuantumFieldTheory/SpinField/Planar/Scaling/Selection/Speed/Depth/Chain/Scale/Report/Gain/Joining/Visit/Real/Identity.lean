module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Nil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Motion

/-! An equality on all finite real arcs gives simultaneous exact equalities on the stationary zero set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Filter Letter.Period.Magnetic
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries QuotientRing Jet RealJet)
open MvPowerSeries
open scoped Topology

variable {ι σ Λ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    {Z : ι → MvPowerSeries ι ℝ} {g : σ → (ι → ℝ) → ℝ}
    {f h : Λ → (ι → ℝ) → ℝ}

theorem arc_identity (hi : Generates (fun i => complexSeries ι (Z i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : ∀ i, constantCoeff (Z i) = 0)
    (ha : ∀ᶠ z in 𝓝 0, ∀ i, AnalyticAt ℝ (f i) z ∧ AnalyticAt ℝ (h i) z)
    (he : ∀ M n : ℕ, n ≤ M → ∀ ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n,
      ∀ i, Germ.specialize ψ (Germ.formal (f i)) = Germ.specialize ψ (Germ.formal (h i))) :
    ∀ᶠ z in 𝓝 0, (fun j => g j z) = 0 → ∀ i, f i z = h i z := by
  have hf (i : Λ) : Realizes Z (Germ.formal (f i)) (f i) :=
    Realizes.of_sample (ha.self_of_nhds i).1 fun _ => rfl
  have hh (i : Λ) : Realizes Z (Germ.formal (f i)) (h i) := by
    refine Realizes.of_sample (ha.self_of_nhds i).2 fun M => ?_
    refine Letter.Period.Separated.ext fun n hn ψ => Subtype.ext ?_
    exact he M n hn ψ i
  exact Grade.identity hi hg hz hf hh ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
