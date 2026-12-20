module

public import ONModel3D.StatisticalMechanics.LayerChain.Stack
public import ONModel3D.StatisticalMechanics.LayerChain.Marginal

/-! The finite row transition of center-plane/short.md, lines 9–14.
No reversibility of the pair law is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Stack

variable {N : ℕ+} (D : Stack N)

def marginal : C(D.Row,ℝ) := windowDensity N D.B (D.β,D.μ)

def joint : C(D.Row × D.Row,ℝ) := pairDensity D.β D.μ D.B _ D.disjoint

theorem marginal_pos (x : D.Row) : 0 < D.marginal x := windowDensity_pos _ _ _

theorem joint_pos (p : D.Row × D.Row) : 0 < D.joint p := pairDensity_pos _ _ _ _ _ _

theorem joint_right (x : D.Row) :
    (∫ y, D.joint (x,y) ∂reference N D.B) = D.marginal x :=
  integral_pairDensity_right D.gibbs D.disjoint x

theorem joint_left (y : D.Row) :
    (∫ x, D.joint (x,y) ∂reference N D.B) = D.marginal y :=
  integral_pairDensity_left D.stationary D.gibbs D.disjoint y

def transition : C(D.Row × D.Row,ℝ) :=
  ⟨fun p => D.joint p / D.marginal p.1, D.joint.continuous.div
    (D.marginal.continuous.comp continuous_fst) fun p => (D.marginal_pos p.1).ne'⟩

theorem transition_pos (p : D.Row × D.Row) : 0 < D.transition p :=
  div_pos (D.joint_pos p) (D.marginal_pos p.1)

theorem transition_mul (x y : D.Row) : D.transition (x,y) * D.marginal x = D.joint (x,y) :=
  div_mul_cancel₀ _ (D.marginal_pos x).ne'

theorem integral_transition (x : D.Row) : (∫ y, D.transition (x,y) ∂reference N D.B) = 1 := by
  change (∫ y, D.joint (x,y) / D.marginal x ∂reference N D.B) = 1
  rw [integral_div,joint_right,div_self (D.marginal_pos x).ne']

def advance (H : C(D.Row × D.Row,ℝ)) : C(D.Row,ℝ) :=
  ⟨fun x => ∫ y, H (x,y) * D.transition (x,y) ∂reference N D.B, by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := reference N D.B)
        (f := fun x y => H (x,y) * D.transition (x,y))
        (H.continuous.mul D.transition.continuous) isCompact_univ⟩

theorem advance_apply (H : C(D.Row × D.Row,ℝ)) (x : D.Row) :
    D.advance H x = ∫ y, H (x,y) * D.transition (x,y) ∂reference N D.B := rfl

theorem advance_mul (H : C(D.Row × D.Row,ℝ)) (x : D.Row) :
    D.advance H x * D.marginal x = ∫ y, H (x,y) * D.joint (x,y) ∂reference N D.B := by
  rw [advance_apply,← integral_mul_const]
  simp only [mul_assoc,transition_mul]

theorem integral_row (i : ℕ) (F : C(D.Row,ℝ)) :
    (∫ σ, F (D.row i σ) ∂D.μ.toMeasure) = ∫ x, F x * D.marginal x ∂reference N D.B := by
  refine Eq.trans ?_ (integral_windowDensity (resamplesWindow_of_gibbs D.gibbs _) F)
  have h := integral_translate (D.offset i) D.μ (observe F).continuous
  rw [(translationInvariant_iff _).mp D.stationary] at h
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards with σ
  rw [row, ← zero_add (D.offset i), ← shiftRead_shift, shiftRead_zero, zero_add]
  rfl

theorem integral_rows (i : ℕ) (H : C(D.Row × D.Row,ℝ)) :
    (∫ σ, H (D.row i σ,D.row (i+1) σ) ∂D.μ.toMeasure) =
      ∫ x, ∫ y, H (x,y) * D.joint (x,y) ∂reference N D.B ∂reference N D.B := by
  let a : Site := Pi.single D.k 1
  have hc : Continuous fun σ => H (shiftRead D.B 0 σ, shiftRead D.B a σ) :=
    H.continuous.comp ((continuous_shiftRead _ _).prodMk (continuous_shiftRead _ _))
  have h := integral_translate (D.offset i) D.μ hc
  rw [(translationInvariant_iff _).mp D.stationary] at h
  refine Eq.trans ?_ (h.symm.trans (integral_pairDensity D.gibbs D.disjoint H))
  simp only [shiftRead_shift, zero_add, row, offset_succ, a, add_comm (D.offset i)]

end Stack

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
