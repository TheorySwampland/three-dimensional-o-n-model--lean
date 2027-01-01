module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Border
import Mathlib.Analysis.Normed.Ring.Units

/-! The actual bordered inverse is analytic and satisfies the finite entry identity near the measured sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Filter
open scoped Topology Classical Ring

namespace Block

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] {F : Frame κ} {o : F.Tables} {u : Wide} {V : Family → ℝ}
    {x : (ι → ℝ) → Table.Map F.Tone} {m : ℕ} [NeZero m]
    (S : F.Quantity o (κ × κ)) (T : F.Quantity o (κ × Fin m)) (l : Fin m → κ → ℝ)
    (hs : S.weight = Weight.one) (ht : T.weight = Weight.one)
    (hV : Steady F.cost F.period_pos o V)
    (hi : IsUnit (border l (bounded (Sum.elim (S.form V) (T.form V)))))
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)

def machine (u : Wide) (x : (ι → ℝ) → Table.Map F.Tone) (z : ι → ℝ) :=
  border l (bounded (Sum.elim (S.form (chart o u x z)) (T.form (chart o u x z))))

include hx h₀ hs ht in
theorem machine_analytic : AnalyticAt ℝ (machine S T l u x) 0 := by
  let U := S.elim T hs ht
  have ha := (U.analytic_sampled u).comp_of_eq (sheet_analytic o u hx) (sheet_base o u h₀)
  have hb : AnalyticAt ℝ (border l) (U.sampled u o) :=
    analyticAt_const.add ((borderLinear κ m).analyticAt _)
  have he := (sheet_analytic o u hx).continuousAt.tendsto
  rw [sheet_base o u h₀] at he
  refine (hb.comp_of_eq ha (congrArg (U.sampled u) (sheet_base o u h₀))).congr ?_
  filter_upwards [he.eventually (U.sampled_eq rfl)] with z hz
  change border l (U.sampled u (sheet o u x z)) = _
  rw [hz u,show U = S.elim T hs ht from rfl,Symbol.elim_form]
  rfl

include hx h₀ in
theorem machine_inverse : ∀ᶠ z in 𝓝 0, ∀ i j,
    ∑ k, scalar o u x (Symbol.bordered S T hs ht hV l hi) (i,k) z *
      entry k j (machine S T l u x z) =
    entry i j (1 : ((κ ⊕ Fin m) → ℝ) →L[ℝ] (κ ⊕ Fin m) → ℝ) := by
  have he : IsUnit (machine S T l u x 0) := by
    rw [machine,chart,sheet_base o u h₀,hV u]
    exact hi
  filter_upwards [(machine_analytic S T l hs ht hx h₀).continuousAt.eventually
    (Units.isOpen.mem_nhds he)] with z hz i j
  have hh (k) : scalar o u x (Symbol.bordered S T hs ht hV l hi) (i,k) z =
      entry i k (machine S T l u x z)⁻¹ʳ := by
    unfold scalar Symbol.bordered
    erw [Symbol.through_form]
    rw [Symbol.elim_form]
    rfl
  simp only [hh]
  rw [← entry_comp]
  exact congrArg (entry i j) (Ring.inverse_mul_cancel _ hz)

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
