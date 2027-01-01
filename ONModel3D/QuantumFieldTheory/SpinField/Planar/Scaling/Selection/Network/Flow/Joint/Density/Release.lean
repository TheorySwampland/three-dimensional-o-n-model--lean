module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Series

/-! Read the absolutely summable release kernel at the same analytic chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module Filter
open Letter.Period Letter.Period.Magnetic.Germ
open scoped Topology

variable {κ ι P : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace P]
    {F : Frame κ} {o : F.Tables} {u : Wide} {x : (ι → ℝ) → Table.Map F.Tone}
    (D : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

include hx h₀ in
theorem released (S : F.Quantity o (P × ℕ)) (hs : S.weight = Weight.one)
    (p : P) (μ : Dual ℝ (Separated.Quotient D M)) :
    HasSum (fun n => F.release n * μ (read o u x D M S (p,n)))
      (μ (sample D M (fun z => ∫ n : ℕ, F.release n * scalar o u x S (p,n) z ∂Measure.count))) := by
  let T := S.map ∘ sheet o u x
  let f (n : ℕ) := (u,p,n)
  have hf : Measurable f := .of_discrete
  have hi : Integrable F.release Measure.count := integrable_count_iff.mpr F.release_summable
  have ha : AnalyticAt ℝ T 0 :=
    S.analytic.comp_of_eq (sheet_analytic o u hx) (sheet_base o u h₀)
  obtain ⟨hI,hE⟩ := exchange hf hi D M ha 1 μ
  have h := (integrable_count_iff.mp hI).of_norm.hasSum
  rw [count_series h] at hE
  have ht := (sheet_analytic o u hx).continuousAt.tendsto
  rw [sheet_base o u h₀] at ht
  have he : ∀ᶠ z in 𝓝 0, ∀ n, scalar o u x S (p,n) z = T z (f n) * 1 := by
    filter_upwards [ht.eventually S.eval] with z hz n
    have hg := hz u (p,n)
    rw [hs,Weight.one_level] at hg
    exact hg.symm
  have hb := Slot.Grid.congr D M (f := fun z =>
      ∫ n : ℕ, F.release n * scalar o u x S (p,n) z ∂Measure.count)
    (g := fun z => ∫ n : ℕ, F.release n * (T z (f n) * 1) ∂Measure.count)
    (he.mono fun z hz => by simp only [hz])
  rw [hb,hE]
  refine h.congr_fun fun n => ?_
  exact congrArg (F.release n * ·) (congrArg μ (Slot.Grid.congr D M (he.mono fun z hz => hz n)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
