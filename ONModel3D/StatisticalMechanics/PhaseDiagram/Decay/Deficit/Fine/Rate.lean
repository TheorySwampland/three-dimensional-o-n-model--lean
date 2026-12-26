module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Allowance

/-! A high order smoothing may be charged at a lower order. Changing the gain
leaves the geometry, the valid readings, and their capacities fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open MeasureTheory Finset Cumulant Cumulant.Model

def rated (P : Param) (k : ℕ) : Param := { P with K := k }

namespace Choice

variable {ι Ω : Type} [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω}
  {W : Choice ι Ω μ} {l : ℕ} {i : ι} {a : ℝ}

/-- Set the gain used for charging errors. -/
def relax (W : Choice ι Ω μ) (γ : ℕ → ℝ) : Choice ι Ω μ :=
  { W with base := { W.base with gain := γ } }

omit [DecidableEq ι] in
theorem CanJoin.relax_gain (h : W.CanJoin l i a) (γ : ℕ → ℝ) :
    (W.relax γ).CanJoin l i a := by
  intro U hU
  have v := h U hU
  exact ⟨v.time,v.pos,v.lip,v.mean,v.filter,v.moment,v.count,v.home,v.home'⟩

theorem Ready.relax_gain [Fintype ι] {H : Finset ι} {e e' : ℕ} {s : State ι} {D : Dress ι Ω Unit}
    (h : W.Ready H a l e e' s D) (γ : ℕ → ℝ) :
    (W.relax γ).Ready H a l e e' s D := by
  refine ⟨fun U hU => ?_,h.single⟩
  have v := h.valid U hU
  refine ⟨v.family,fun k => ?_,v.total,v.budget,v.keep,v.same,v.coef⟩
  have w := v.entry k
  exact ⟨w.time,w.pos,w.lip,w.mean,w.filter,w.moment,w.count,w.home,w.home'⟩

theorem relax_good (h : ∀ U, (W.view U).Good) {γ : ℕ → ℝ}
    (h₁ : ∀ l, W.base.gain l ≤ γ l) (h₂ : ∀ l, γ l ≤ 1) :
    ∀ U, ((W.relax γ).view U).Good := by
  intro U
  have v := h U
  refine ⟨v.extra_tame,v.extra_square,v.extra_le,v.extra_field,v.label,v.norm,v.near,
    v.radius,v.kernel,v.bound,v.size_pos,v.size_anti,v.moment,v.cut,v.deep,
    fun l => (v.gain_pos l).trans_le (h₁ l),h₂,?_⟩
  intro j r hr hrl hj C i hi hf C' hC F A hF hA G B hG
  have e := v.separate j r hr hrl hj C i hi hf C' hC F A hF hA G B hG
  have ht : 0 ≤ A * ∏ k ∈ C', B k :=
    nonneg_of_mul_nonneg_right ((abs_nonneg _).trans e) (v.gain_pos j)
  exact e.trans (mul_le_mul_of_nonneg_right (h₁ j) ht)

end Choice

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
