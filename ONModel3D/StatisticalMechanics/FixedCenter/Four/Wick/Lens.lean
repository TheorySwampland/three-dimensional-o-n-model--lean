module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Weight

/-! Continuous linear averages on tests restricted to the closed unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick

open Function Filter MeasureTheory
open scoped Topology

variable {E : Type} [NormedAddCommGroup E]
  {L : (E → ℝ) → ℝ} {f g : E → ℝ}

/-- No value on a discontinuous test enters the linearity hypotheses. -/
structure Lens (L : (E → ℝ) → ℝ) : Prop where
  add : ∀ {f g : E → ℝ}, Continuous f → Continuous g →
    L (fun y => f y + g y) = L f + L g
  scale : ∀ (c : ℝ) {f : E → ℝ}, Continuous f → L (fun y => c * f y) = c * L f
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 ≤ t → ∀ {f : E → ℝ}, Continuous f →
    (∀ y, ‖y‖ ≤ 1 → |f y| ≤ t) → |L f| ≤ t * C

namespace Lens
variable (p : Lens L)
include p

theorem sub (hf : Continuous f) (hg : Continuous g) :
    L (fun y => f y - g y) = L f - L g := by
  simpa only [Pi.mul_apply,neg_one_mul,sub_eq_add_neg] using (p.add hf
    (continuous_const.mul hg : Continuous fun y => (-1:ℝ) * g y)).trans
      (congrArg (L f + ·) (p.scale (-1) hg))

theorem zero : L (fun _ => 0) = 0 := by
  simpa using p.scale 0 (continuous_const (y := (0:ℝ)))

theorem sum {ι : Type*} (s : Finset ι) {u : ι → E → ℝ} (hu : ∀ i, Continuous (u i)) :
    L (fun y => ∑ i ∈ s, u i y) = ∑ i ∈ s, L (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p.zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [p.add (hu i) (continuous_finsetSum _ fun j _ => hu j),ih]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem continuous {X : Type} [TopologicalSpace X] {a : X → E → ℝ}
    (ha : Continuous (uncurry a)) : Continuous fun z => L (a z) := by
  let K := Metric.closedBall (0:E) 1
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let A : C(X × K,ℝ) := ⟨fun p => a p.1 p.2.val,
    ha.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩
  have hs (z : X) : Continuous (a z) := ha.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,_,hC⟩ := p.bound
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (g := fun z => ‖A.curry z - A.curry x‖ * C) ?_ ?_)
  · intro z
    rw [Real.norm_eq_abs,← p.sub (hs z) (hs x)]
    refine hC (norm_nonneg _) ((hs z).sub (hs x)) fun y hy => ?_
    let w : K := ⟨y,by simpa [K] using hy⟩
    exact (Real.norm_eq_abs _).symm.le.trans ((A.curry z - A.curry x).norm_coe_le_norm w)
  · simpa using (((A.curry.continuous.tendsto x).sub_const (A.curry x)).norm.mul_const C)

end Lens

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick
end
