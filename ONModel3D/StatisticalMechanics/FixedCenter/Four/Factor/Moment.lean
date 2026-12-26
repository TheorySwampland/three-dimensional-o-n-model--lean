module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor.Direction
public import ONModel3D.StatisticalMechanics.LeeYang.Comparison
public import ONModel3D.StatisticalMechanics.LeeYang.Taylor
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! Passage from stable polynomials to mixed moments of the charge readings.
Only real parts enter this passage, so it does not require a separate
reflection-symmetry hypothesis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor

open LeeYang MvPolynomial MeasureTheory Filter
open scoped Topology

variable {N : ℕ+} {I : Type*} [Fintype I] {b : Fin N} {u v x : Axis I N → ℝ}
  {H : (I → Spin N) → ℝ} {U V : (I → Spin N) → ℂ}
  {P : ℕ → MvPolynomial (Axis I N) ℝ} {M r : ℝ}

def mixed (H : (I → Spin N) → ℝ) (U V : (I → Spin N) → ℂ) (i j : ℕ) :=
  mean H fun σ => ((U σ)^i * (V σ)^j).re

private theorem mixed_limit
    (hr : Reads b x P (fun σ => (Real.exp (H σ + r) : ℂ)) M)
    (hu : u none = 0) (hv : v none = 0) (i j : ℕ) :
    Tendsto (fun m => (partition (fun σ => H σ + r))⁻¹ *
      eval x ((dir u)^[i] ((dir v)^[j] (P m)))) atTop
      (𝓝 (mixed H (signal b u) (signal b v) i j)) := by
  have h := (hr.iterate_dir hv j).iterate_dir hu i
  have hi := h.1.integrable_of_hasCompactSupport (μ := prior I N) (.of_compactSpace _)
  have ht := (Complex.continuous_re.tendsto _).comp h.tendsto
  let W (σ : I → Spin N) := signal b u σ ^ i * (signal b v σ ^ j * (Real.exp (H σ + r):ℂ))
  have he : (∫ σ, (W σ).re ∂prior I N) = (∫ σ, W σ ∂prior I N).re := integral_re hi
  unfold W at he
  rw [← he] at ht
  simp only [← mul_assoc, Complex.re_mul_ofReal] at ht
  rw [mixed, ← mean_add_const H _ r, mean, div_eq_inv_mul]
  exact ht.const_mul _

variable [Nonempty I]

theorem mixed_rows (h : Admits b H) (hu : u ∈ causal I b) (hv : v ∈ causal I b)
    (he : signal b u = U) (hf : signal b v = V) :
    Row 1 (mixed H U V 1 0) (mixed H U V 2 0) (mixed H U V 0 1)
      (mixed H U V 1 1) (mixed H U V 2 1) ∧
    Row (mixed H U V 0 1) (mixed H U V 1 1) (mixed H U V 2 1)
      (mixed H U V 0 2) (mixed H U V 1 2) (mixed H U V 2 2) := by
  subst U V
  obtain ⟨hc,x,P,M,r,_,hs,hr⟩ := h
  have ht := mixed_limit hr hu.1 hv.1
  have h₀ := ht 0 0
  have he : mixed H (signal b u) (signal b v) 0 0 = 1 := by
    simp only [mixed, pow_zero, mul_one, Complex.one_re]
    exact LayerBridge.Capacity.mean_const hc _
  rw [he] at h₀
  have hh : ∀ᶠ m in atTop, Test x u v (P m) ∧ Test x u v (dir v (P m)) := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hd : 2 ≤ level I m :=
      (Nat.le_mul_of_pos_right 2 hm).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos)
    have hP : Regular b (level I m) (P m) := ⟨by omega, (hs m hm).1, (hs m hm).2⟩
    exact hP.tests hd hu hv x
  let z := (partition (fun σ => H σ + r))⁻¹
  constructor
  · refine Row.limit h₀ (ht 1 0) (ht 2 0) (ht 0 1) (ht 1 1) (ht 2 1) ?_
    filter_upwards [hh] with m hm
    exact Row.scale hm.1 z
  · refine Row.limit (ht 0 1) (ht 1 1) (ht 2 1) (ht 0 2) (ht 1 2) (ht 2 2) ?_
    filter_upwards [hh] with m hm
    exact Row.scale hm.2 z

omit [Nonempty I] in
theorem mixed_swap (H : (I → Spin N) → ℝ) (U V : (I → Spin N) → ℂ) (i j : ℕ) :
    mixed H V U i j = mixed H U V j i := by
  simp only [mixed, mul_comm ((V _) ^ i)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Factor
end
