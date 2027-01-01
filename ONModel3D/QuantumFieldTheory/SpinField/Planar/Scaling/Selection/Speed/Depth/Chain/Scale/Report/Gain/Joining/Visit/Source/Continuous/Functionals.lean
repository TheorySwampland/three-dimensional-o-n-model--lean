module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Nil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Bound

/-! One stationary neighborhood works simultaneously for every continuous linear functional which vanishes on all finite samples of the analytic table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Regularity

open Filter Module
open Letter.Period.Magnetic
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)
open scoped Classical Topology

variable {ι κ E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : ι → MvPowerSeries ι ℝ} {g : κ → (ι → ℝ) → ℝ}
    {u : (ι → ℝ) → E} {z : ι → ℝ}

def Tested (Z : ι → MvPowerSeries ι ℝ) (u : (ι → ℝ) → E) (z : ι → ℝ) :=
  ∀ T : E →L[ℝ] ℝ, (∀ M : ℕ, Germ.sample Z M (T ∘ u) = 0) → T (u z) = 0

theorem tested [CompleteSpace E] (hi : Generates (fun i => complexSeries ι (Z i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (hu : AnalyticAt ℝ u 0) :
    ∀ᶠ z in 𝓝 0, (fun i => g i z) = 0 → Tested Z u z := by
  let I := {T : E →L[ℝ] ℝ // ∀ M, Germ.sample Z M (T ∘ u) = 0}
  let f (T : I) := T.val ∘ u
  let p (_ : I) := (0 : MvPowerSeries ι ℝ)
  let k (_ : I) (_ : ι → ℝ) := (0:ℝ)
  have hf (T : I) : Realizes Z (p T) (f T) := by
    refine Realizes.of_sample ((T.val.analyticAt _).comp hu) fun M => ?_
    exact (map_zero _).trans (T.property M).symm
  have hk (T : I) : Realizes Z (p T) (k T) := by
    refine Realizes.of_sample analyticAt_const fun M => ?_
    simp only [p,k,map_zero,Germ.sample_const,zero_smul]
  have ha : ∀ᶠ z in 𝓝 0, ∀ T, AnalyticAt ℝ (f T) z ∧ AnalyticAt ℝ (k T) z :=
    hu.eventually_analyticAt.mono fun _ h T => ⟨(T.val.analyticAt _).comp h,analyticAt_const⟩
  filter_upwards [Grade.identity hi hg hz hf hk ha] with z h hs T hT
  exact h hs ⟨T,hT⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Regularity
end
