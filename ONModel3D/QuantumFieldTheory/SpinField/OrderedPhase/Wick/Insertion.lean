module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Moments
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Laplace
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialMirror

/-! An insertion replaces one spatial test by its negative Laplacian.
This continuous operation commutes with every group translation and
preserves either strict side of a gap, including its boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Wick

open Critical (RealTest)

variable {N : ℕ+} {μ : FieldLaw N} {n : ℕ}

def laplaceTests (i : Fin n) (f : Fin n → RealTest) : Fin n → RealTest :=
  Function.update f i (negativeLaplace (f i))

theorem laplaceTests_self (i : Fin n) (f : Fin n → RealTest) :
    laplaceTests i f i = negativeLaplace (f i) := Function.update_self ..

theorem laplaceTests_other {i j : Fin n} (h : j ≠ i) (f : Fin n → RealTest) :
    laplaceTests i f j = f j := Function.update_of_ne h _ _

def MomentData.insertion (h : MomentData μ) (a : Fin n → SpinSpace N) (i : Fin n) :
    (Fin n → RealTest) →ₘₗ[ℝ] ℝ :=
  (h.moment a).compLinearMap fun j =>
    if j = i then negativeLaplaceCLM.toLinearMap else LinearMap.id

theorem MomentData.insertion_apply (h : MomentData μ) (a : Fin n → SpinSpace N)
    (i : Fin n) (f : Fin n → RealTest) :
    h.insertion a i f = h.moment a (laplaceTests i f) := by
  rw [insertion, MultilinearMap.compLinearMap_apply]
  apply congrArg (h.moment a)
  funext j
  by_cases hij : j = i
  · subst j
    simp only [ite_true, ContinuousLinearMap.coe_coe,negativeLaplaceCLM_apply,laplaceTests_self]
  · simp only [hij, ite_false, LinearMap.id_apply, laplaceTests_other hij]

theorem MomentData.continuous_insertion (h : MomentData μ) (a : Fin n → SpinSpace N)
    (i : Fin n) : Continuous (h.insertion a i) := by
  have hc : Continuous (laplaceTests i) := by
    apply continuous_pi
    intro j
    by_cases hij : j = i
    · subst j
      simp only [laplaceTests_self,← negativeLaplaceCLM_apply]
      exact negativeLaplaceCLM.continuous.comp (continuous_apply _)
    · simp only [laplaceTests_other hij]
      exact continuous_apply _
  exact ((h.continuous_moment a).comp hc).congr fun f => (h.insertion_apply a i f).symm

theorem laplaceTests_compact {f : Fin n → RealTest} (hf : ∀ i, HasCompactSupport (⇑(f i)))
    (i j : Fin n) : HasCompactSupport (⇑(laplaceTests i f j)) := by
  by_cases hj : j = i
  · subst j
    rw [laplaceTests_self]
    exact hasCompactSupport_negativeLaplace (hf _)
  · rw [laplaceTests_other hj]
    exact hf _

theorem laplaceTests_move (w : Normal) (s : Finset (Fin n)) (t : ℝ)
    (i : Fin n) (f : Fin n → RealTest) :
    laplaceTests i (moveTests w s t f) = moveTests w s t (laplaceTests i f) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [laplaceTests_self]
    by_cases hi : i ∈ s <;> simp [moveTests,hi,laplaceTests_self,negativeLaplace_shiftProbe]
  · rw [laplaceTests_other hj]
    simp only [moveTests,laplaceTests_other hj]

private theorem laplace_level_zero (w : Normal) (f : RealTest) (x : Point 2)
    (ε : ℝ) (hε : ε ≠ 0)
    (hf : ∀ y, f y ≠ 0 → ε * w.level y < ε * w.level x) :
    negativeLaplace f x = 0 := by
  let p (t : ℝ) := x + (t * ε) • w.vector
  have hp : Tendsto p (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous p := continuous_const.add ((continuous_id.mul continuous_const).smul
      continuous_const)
    simpa only [p,zero_mul,zero_smul,add_zero] using
      (h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := (0:ℝ))))
  have hc : tsupport ⇑f ⊆ {y | ε * w.level y ≤ ε * w.level x} :=
    closure_minimal (fun y hy => (hf y hy).le)
      (isClosed_le (continuous_const.mul w.continuous_level) continuous_const)
  refine tendsto_nhds_unique_of_eventuallyEq ((negativeLaplace f).continuous.continuousAt.tendsto.comp hp)
    tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  by_contra h
  have hle := hc (tsupport_negativeLaplace_subset f (subset_tsupport (negativeLaplace f) h))
  change ε * w.level (x + (t * ε) • w.vector) ≤ _ at hle
  rw [w.level_add,w.level_smul,mul_add] at hle
  have ht' : 0 < t := ht
  linarith only [hle,mul_pos (mul_pos ht' (sq_pos_of_ne_zero hε)) w.level_pos]

theorem SplitAt.laplaceTests {w : Normal} {s : Finset (Fin n)} {a : ℝ}
    {f : Fin n → RealTest} (hs : SplitAt w s a f) (i : Fin n) :
    SplitAt w s a (laplaceTests i f) := by
  constructor
  · intro j hj x hx
    by_cases h : j = i
    · subst j
      rw [laplaceTests_self] at hx
      by_contra! hle
      exact hx (laplace_level_zero w _ x 1 one_ne_zero fun y hy => by
        simpa only [one_mul] using (hs.1 i hj y hy).trans_le hle)
    rw [laplaceTests_other h] at hx
    exact hs.1 j hj x hx
  · intro j hj x hx
    by_cases h : j = i
    · subst j
      rw [laplaceTests_self] at hx
      by_contra! hle
      exact hx (laplace_level_zero w _ x (-1) (by norm_num) fun y hy => by
        simpa only [neg_one_mul,neg_lt_neg_iff] using hle.trans_lt (hs.2 i hj y hy))
    rw [laplaceTests_other h] at hx
    exact hs.2 j hj x hx

theorem MomentData.gap_insertion (h : MomentData μ) (a : Fin n → SpinSpace N)
    (ha : GapAnalytic (h.moment a)) (i : Fin n) : GapAnalytic (h.insertion a i) := by
  intro w s c f hf hs
  simp only [h.insertion_apply,laplaceTests_move]
  exact ha w s c _ (laplaceTests_compact hf i) (hs.laplaceTests i)

end Wick

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
