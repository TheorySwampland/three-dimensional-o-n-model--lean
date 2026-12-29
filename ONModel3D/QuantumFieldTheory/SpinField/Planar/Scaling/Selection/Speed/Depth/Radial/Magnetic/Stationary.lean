module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Stationary

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic

open Filter Asymptotics Module Chain.Scale
open UniqueCFT.Rigidity.Arc (complexSeries)
open Layer.Word Residue Residue.Restriction Meet Meet.Detection
open Meet.Trajectory Meet.Posterior
open scoped Topology Chain.Scale.Nearby

variable {ι A X : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {b : Basis ι ℝ X}
    {σ E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter σ}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}
    {v : FormalMultilinearSeries ℝ ℝ X} {a : Terminal.Arc ι}
    {c : Letter.Pattern A → ℝ}

open Meet.Resolvent
open UniqueCFT.Rigidity.Arc (scalar)

variable [Fintype A] [l.NeBot]
    {B : Reading.Tests A E} {t : Base σ V (E →L[ℝ] ℝ)}
    {r : σ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {F : ι → MvPowerSeries ι ℝ} {Z : (ι → ℝ) → Nearby.TableSpace A}

/-- Stationary contact on every finite jet follows from the same
analytic lift that gives the real stationary reference. -/
theorem stationary (h : Limits l b (B.cylinders.words t r) p)
    (hc : ∀ x, 0 < c x) (hb : ∀ x, c x * ‖B.word x.1 x.2‖ ≤ 1)
    (hdec : Tendsto (fun x => c x * ‖B.word x.1 x.2‖) cofinite (𝓝 0))
    (hs : BoundedCoeff l (signal t r 0))
    (hZ : AnalyticAt ℝ Z 0)
    (hI : ∀ x, complexSeries ι (MvPowerSeries.C (c x) * p 0 x) - scalar (fun y => Z y x) ∈
      forceIdeal (fun i => complexSeries ι (F i))) :
    Fixed.Stationary l b (fun i => complexSeries ι (F i)) (Z ∘ b.equivFunL)
      (Report.raw (Alphabet.read B c hc hb) t r) := by
  intro γ v hγ h₀ a ha hr m hm
  have hz₀ : (b.equivFunL ∘ γ) 0 = 0 := by rw [Function.comp_apply,h₀,map_zero]
  have hz : AnalyticAt ℝ ((Z ∘ b.equivFunL) ∘ γ) 0 :=
    hZ.comp_of_eq (Fixed.chart_series b hγ).analyticAt hz₀
  obtain ⟨u,hu⟩ := expands_of_analytic hz
  have hv : v 0 = 0 := by
    ext
    rw [hγ.coeff_zero,h₀]
    rfl
  refine ⟨u,hu,fun k hk => row_limit h hv ha hr hc hb hdec hs k (u k) ?_⟩
  exact Trace.coeff b hZ hI hγ h₀ ha hr hu k (fun i j hj => hm i j (hj.trans_lt hk))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic
end
