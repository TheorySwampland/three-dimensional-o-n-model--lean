module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Test

/-! Average the sampled entries of a weighted symbol. Fairness
is required only at the point where the symbol is read. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module Filter
open Letter.Period Letter.Period.Magnetic.Germ
open scoped Topology

variable {P Y κ ι : Type} [MeasurableSpace P] [MeasurableSpace Y] [Fintype ι] [DecidableEq ι]
    {F : Frame κ} {o : F.Tables} {u : Wide} {x : (ι → ℝ) → Table.Map F.Tone}
    (D : ι → MvPowerSeries ι ℝ) (M : ℕ)
    {ν : Measure Y} [SFinite ν] {g : P × Y → ℝ} {A : P → ℝ} {K : ℝ}
    (S : F.Quantity o (P × Y)) {c : Weight P}
    (hc : S.weight = c.pull Prod.fst measurable_fst)
    (hg : Measurable g) (hA : Measurable A) (hA' : ∀ p, 0 < A p) (hK : 0 ≤ K)

theorem average_read (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    {p : P} (hp : Fair ν g A K p) (μ : Dual ℝ (Separated.Quotient D M)) :
    Integrable (fun y => g (p,y) * μ (read o u x D M S (p,y))) ν ∧
    μ (read o u x D M (S.average ν c hc hg hA hA' hK) p) =
      ∫ y, g (p,y) * μ (read o u x D M S (p,y)) ∂ν := by
  let T := S.map ∘ sheet o u x
  let f (y : Y) := (u,p,y)
  have hf : Measurable f := measurable_const.prodMk measurable_prodMk_left
  have ht : AnalyticAt ℝ T 0 :=
    S.analytic.comp_of_eq (sheet_analytic o u hx) (sheet_base o u h₀)
  have he (y) : read o u x D M S (p,y) = sample D M (fun z => T z (f y) * c.level u p) := by
    rw [sample_form o u D M hx h₀ S,hc]
    rfl
  simp only [he]
  have h := exchange hf (hp.integrable hg) D M ht (c.level u p) μ
  refine ⟨h.1,Eq.trans (congrArg μ ?_) h.2⟩
  have hs := (sheet_analytic o u hx).continuousAt.tendsto
  rw [sheet_base o u h₀] at hs
  apply Slot.Grid.congr
  filter_upwards [hs.eventually S.eval] with z hz
  rw [scalar,Symbol.average_form S c hc hg hA hA' hK _ hp]
  refine integral_congr_ae (.of_forall fun y => congrArg (g (p,y) * ·) ?_)
  have hh := hz u (p,y)
  rw [hc] at hh
  exact hh.symm

theorem unfair {p : P} (hp : ¬ Fair ν g A K p) :
    read o u x D M (S.average ν c hc hg hA hA' hK) p = 0 := by
  classical
  have he : scalar o u x (S.average ν c hc hg hA hA' hK) p = fun _ => 0 := by
    funext z
    change Weight.trim c (c.grow A hA hA') A 1 p *
      (∫ y, fairKernel ν g A K (p,y) * S.form (chart o u x z) (p,y) ∂ν) = 0
    simp only [fairKernel,ite_eq_right hp,zero_mul,integral_zero,mul_zero]
  rw [read,he,sample_const,zero_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
