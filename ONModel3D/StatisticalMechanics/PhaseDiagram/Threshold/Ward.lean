module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutBound

/-! The Ward identity and two-ended cut bound on an injective torus
chart, continuity/cut.md, equations (6) and (7). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory Infrared
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Cut

variable {N : ℕ+} {i j : Fin N} {T : Type} [AddCommGroup T] [Fintype T]
  {p : Site →+ T} {β : ℝ} {S : Finset Site} {a b : Site}

theorem torus_ward (hs : IsSpinSymmetric (torusState N β p)) (h : i ≠ j)
    (ha : a ∈ S) (hn : b ∉ S) (hi : Set.InjOn p (↑(neighborhood S ∪ {a,b}) : Set Site)) :
    spinTwoPoint (torusState N β p) (b-a) / (N : ℝ) =
      β * ∑ e ∈ crossing S, difference (speed S) e *
        ∫ σ, cross i j a b σ * Cut.current i j e.1 (target e) σ
          ∂(torusState N β p).toMeasure := by
  let ν := torusState N β p
  have hw : (∫ σ, cross j j a b σ ∂ν.toMeasure) =
      β * ∫ σ, cross i j a b σ * score (generator i j) (speed S) σ ∂ν.toMeasure := by
    let A := generator i j
    refine integral_variation (continuous_flow A (speed S)) (flow_zero A (speed S))
      (continuous_cross i j a b) (continuous_cross j j a b) (exchange N (speed S)).continuous
      (continuous_score A (speed S)) (hasDerivAt_cross h ha hn)
      (hasDerivAt_exchange A (speed S)) ?_
    intro t
    refine torus_twist β (speed S).support {a,b} (by rwa [speed_support])
      (fun x => A.rotation (t * speed S x)) ?_ _ (continuous_cross i j a b) ?_
    · intro x hx
      rw [Finsupp.notMem_support_iff.mp hx, mul_zero, A.rotation_zero]
    · intro σ τ he
      rw [cross, cross, he a (by simp), he b (by simp)]
  rw [← hs.coordinate_pair (stationary_torusState N β p) j a b,
    ← show cross j j a b = (fun σ : SpinConfiguration N => (σ a).val j * (σ b).val j) from rfl,
    hw]
  congr 1
  let X (e : LatticeBond) (σ : SpinConfiguration N) :=
    difference (speed S) e * (cross i j a b σ * Cut.current i j e.1 (target e) σ)
  have hint (e : LatticeBond) : Integrable (X e) ν.toMeasure :=
    (((continuous_cross i j a b).mul (continuous_current i j e.1 (target e))).const_mul _
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : cross i j a b σ * score (generator i j) (speed S) σ =
      ∑ e ∈ crossing S, X e σ := by
    rw [score, speed_support, Finset.mul_sum, crossing, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [generator_current]
    by_cases hd : difference (speed S) e = 0
    · simp [hd]
    · rw [ite_eq_left hd]
      exact mul_left_comm _ _ _
  simp only [he]
  rw [integral_finsetSum _ (fun e _ => hint e)]
  simp only [X, integral_const_mul, ν]

theorem torus_cut (hf : Cut.FourBound (torusState N β p) i j)
    (hs : IsSpinSymmetric (torusState N β p)) (h : i ≠ j)
    (hp : HasPositiveSpinMoments (torusState N β p)) (hb : 0 ≤ β)
    (ha : a ∈ S) (hn : b ∉ S) (hi : Set.InjOn p (↑(neighborhood S ∪ {a,b}) : Set Site)) :
    (N : ℝ) * spinTwoPoint (torusState N β p) (b-a) ≤
      β * Real.exp 2 * ∑ e ∈ crossing S,
        edgeSum (torusState N β p) a e * edgeSum (torusState N β p) b e := by
  let ν := torusState N β p
  let X (e : LatticeBond) := difference (speed S) e *
    ∫ σ, cross i j a b σ * Cut.current i j e.1 (target e) σ ∂ν.toMeasure
  have hw : spinTwoPoint ν (b-a) / (N : ℝ) = β * ∑ e ∈ crossing S, X e :=
    torus_ward hs h ha hn hi
  have hu (e : LatticeBond) (he : e ∈ crossing S) :
      (N : ℝ)^2 * X e ≤ Real.exp 2 * (edgeSum ν a e * edgeSum ν b e) := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans ?_
    unfold X
    rw [abs_mul, abs_difference_crossing he, one_mul]
    exact hf.current hs h hp _ _ _ _
  calc
    _ = β * ((N : ℝ)^2 * ∑ e ∈ crossing S, X e) := by
      rw [mul_left_comm, ← hw, sq, mul_assoc, mul_div_cancel₀ _ (by positivity)]
    _ ≤ _ := by
      rw [mul_assoc β (Real.exp 2)]
      apply mul_le_mul_of_nonneg_left _ hb
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum hu

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
