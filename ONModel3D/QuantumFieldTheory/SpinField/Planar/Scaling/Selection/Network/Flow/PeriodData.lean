module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Sampled

/-! Read the equation of the period from the magnetic table at any one
width. The unknowns, the normalization and the projection do not change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter
open scoped Topology

namespace Frame.Solvable

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Family → ℝ} (s : F.Solvable ι N r o V)

/-- The unknowns of the implicit equation of the period. -/
abbrev Variables (ι : Type*) [Fintype ι] (r : ℕ) :=
  Update (Fin r → ℝ) (ι → ℝ) × Column (Fin r → ℝ) (ι → ℝ) × ((Fin r → ℝ) →L[ℝ] Fin r → ℝ)

/-- All update coefficients for the symmetric combinations of the templates. -/
def coefficients : F.Quantity o (ℕ × (ι × ι)) :=
  F.folded s.ladder rfl s.fold s.spread

/-- Calculate the update coefficients from a single table. -/
def rates (u : Wide) (x : Table.Map F.Tone) : Table.Map (ℕ × (ι × ι)) :=
  s.coefficients.sampled u (F.put o u.width x)

theorem rates_base (u : Wide) :
    s.rates u (F.slice o u.width) = bounded (s.coefficients.form V) := by
  rw [rates,F.put_slice]
  exact s.coefficients.sampled_base rfl s.steady u

theorem rates_analytic (u : Wide) : AnalyticAt ℝ (s.rates u) (F.slice o u.width) := by
  have h : AnalyticAt ℝ (F.put o u.width) (F.slice o u.width) :=
    analyticAt_const.add (((F.inject u.width).analyticAt _).comp
      (analyticAt_id.sub analyticAt_const))
  exact (s.coefficients.analytic_sampled u).comp_of_eq h (F.put_slice o u.width)

theorem rates_form (u : Wide) : ∀ᶠ x in 𝓝 (F.slice o u.width), s.rates u x =
    bounded (s.coefficients.form (value F.cost F.period_pos (F.put o u.width x) u.width)) := by
  have ht : Tendsto (F.put o u.width) (𝓝 (F.slice o u.width)) (𝓝 o) := by
    have hc : Continuous (F.put o u.width) :=
      continuous_const.add ((F.inject u.width).continuous.comp (continuous_id.sub continuous_const))
    simpa only [F.put_slice] using hc.tendsto (F.slice o u.width)
  filter_upwards [ht.eventually (s.coefficients.sampled_eq rfl)] with x hx using hx u

/-- Read the period equation on the space of single tables. -/
def equationAt (u : Wide) :
    Chart.Equation (F.slice o u.width) (Fin r → ℝ) (Variables ι r) (Variables ι r) :=
  { s.equation with
    rhs := s.equation.rhs ∘ s.rates u
    data := s.equation.data.comp_of_eq (s.rates_analytic u) (s.rates_base u)
    fixed := (congrArg s.equation.rhs (s.rates_base u)).trans s.equation.fixed }

theorem rates_widen (u v : Wide) (huv : u.val ≤ v.val) :
    ∀ᶠ x in 𝓝 (F.slice o u.width), s.rates v (F.widen u.val v.val x) = s.rates u x := by
  have ht : Tendsto (F.widen u.val v.val) (𝓝 (F.slice o u.width)) (𝓝 (F.slice o v.width)) :=
    (F.slice_widen s.steady u v huv) ▸ (F.widen u.val v.val).continuous.tendsto _
  filter_upwards [s.rates_form u,ht.eventually (s.rates_form v)] with x h₁ h₂
  rw [h₁,h₂,F.value_put s.steady u v huv]

/-- The reference column and its normalization, together with the four
identities of the regular period equation. -/
structure PeriodData where
  column : Column (Fin r → ℝ) (ι → ℝ)
  project : (ι → ℝ) →L[ℝ] Fin r → ℝ
  normalized : project.comp column = 1
  base : s.equation.base = (functional r (bounded (s.coefficients.form V)),column,0)
  system : ∀ y, s.equation.map y =
    (y.1,y.2.1 - y.1 (Flow.spread y.2.1 (powers (1/2) (carry F.long y.2.2))),project.comp y.2.1)
  rhs : ∀ x, s.equation.rhs x = (functional r x,0,1)
  last : ∀ y, s.equation.last y = y.2.2

namespace PeriodData

variable {s} (d : s.PeriodData)

/-- The equations in the space of tables of one width. -/
theorem formulas (u : Wide) :
    (s.equationAt u).base = (functional r (s.rates u (F.slice o u.width)),d.column,0) ∧
    (∀ y, (s.equationAt u).map y =
      (y.1,y.2.1 - y.1 (Flow.spread y.2.1 (powers (1/2) (carry F.long y.2.2))),d.project.comp y.2.1)) ∧
    (∀ x, (s.equationAt u).rhs x = (functional r (s.rates u x),0,1)) ∧
    ∀ y, (s.equationAt u).last y = y.2.2 := by
  rw [s.rates_base]
  exact ⟨d.base,d.system,fun x => d.rhs (s.rates u x),d.last⟩

include d in
theorem period_zero (u : Wide) : (s.equationAt u).period (F.slice o u.width) = 0 := by
  rw [Chart.Equation.period,Function.comp_apply,Chart.Equation.at_base,(d.formulas u).1,
    (d.formulas u).2.2.2]

end PeriodData

end Frame.Solvable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
