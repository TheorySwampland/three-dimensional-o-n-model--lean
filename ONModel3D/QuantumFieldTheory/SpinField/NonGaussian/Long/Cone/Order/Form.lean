module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Mean
public import Mathlib.Analysis.Complex.Exponential

/-! The one mark form of a finite graph at fixed radii. Small real sources in the comparison at a negatively marked site leave only the leading homogeneous terms, which give a quadratic inequality for arbitrary signed ordinary legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain Bridge.Prediction Bridge.Chain.Projection
open StatisticalMechanics.PhaseDiagram
open scoped Topology ComplexConjugate
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E)
  {q v d w : I → ℝ} {x : I}

/-- The leg profile v ended at the site x. -/
def near (q : I → ℝ) (x : I) (v : I → ℝ) : ℝ := ∑ y, v y * response g q y x

/-- One time mark at x on the path between two leg profiles. -/
def cross (q : I → ℝ) (x : I) (v w : I → ℝ) : ℝ :=
  (∑ y, ∑ z, v y * w z * pairResponse g q y z x) / 2

/-- A signed combination of positive unit charges. -/
def legs (q v : I → ℝ) (z : I → Circle) : ℂ := ∑ y, (v y:ℂ) * Clone.amplitude q z y

omit [Fintype I] [DecidableEq I] in
theorem continuous_amplitude (q : I → ℝ) (i : I) : Continuous fun z => Clone.amplitude q z i :=
  continuous_const.mul (continuous_subtypeVal.comp (continuous_apply i))

omit [DecidableEq I] in
theorem continuous_legs (q v : I → ℝ) : Continuous (legs q v) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_amplitude q y)

private theorem mark (a x : I) (z : I → Circle) :
    conj (Clone.amplitude q z x) * Clone.amplitude q z a =
      Clone.term q (Pi.single a 1) (Pi.single x 1) z := by
  have h₁ := Clone.term_left q 0 (Pi.single x 1) z a
  have h₂ := Clone.term_right q 0 0 z x
  rw [Clone.single,zero_add] at h₁ h₂
  rw [h₁,h₂,Clone.term_zero,mul_one,mul_comm]

private theorem mark₂ (a b x : I) (z : I → Circle) :
    conj (Clone.amplitude q z x) ^ 2 * (Clone.amplitude q z a * Clone.amplitude q z b) =
      Clone.term q (Pi.single b 1 + Pi.single a 1) (Pi.single x 1 + Pi.single x 1) z := by
  have h₁ := Clone.term_left q (Pi.single b 1) (Pi.single x 1 + Pi.single x 1) z a
  have h₂ := Clone.term_right q (Pi.single b 1) (Pi.single x 1) z x
  rw [Clone.single] at h₁ h₂
  rw [h₁,h₂,← mark b x z]
  ring

private theorem unbalanced {p n : I → ℕ} (h : ∑ i, p i ≠ ∑ i, n i) :
    Sector.residual g q p n = 0 := by
  have hz : Sector.tagged g q p n = 0 := Occupation.unbalanced g h q
  rw [Sector.residual,hz,zero_div]

private theorem count_single (a : I) : ∑ i, (Pi.single a 1 : I → ℕ) i = 1 := by simp

theorem average_one (q v : I → ℝ) (x : I) :
    average g q (fun z => conj (Clone.amplitude q z x) * legs q v z) = near g q x v := by
  have he : (fun z => conj (Clone.amplitude q z x) * legs q v z) = fun z =>
      ∑ y, (v y:ℂ) * Clone.term q (Pi.single y 1) (Pi.single x 1) z := by
    funext z
    simp only [legs,Finset.mul_sum,← mark]
    exact Finset.sum_congr rfl fun y _ => mul_left_comm ..
  rw [he,average_sum g _ (Φ := fun y z => (v y:ℂ) * Clone.term q (Pi.single y 1) (Pi.single x 1) z)
    fun y => continuous_const.mul (Clone.term q _ _).continuous]
  exact Finset.sum_congr rfl fun y _ => by
    rw [average_term,Complex.ofReal_re,Sector.residual_single]

theorem average_two (hq : 0 ≤ q) (v w : I → ℝ) (x : I) :
    average g q (fun z => conj (Clone.amplitude q z x) ^ 2 * (legs q v z * legs q w z)) =
      2 * cross g q x v w := by
  have he : (fun z => conj (Clone.amplitude q z x) ^ 2 * (legs q v z * legs q w z)) = fun z =>
      ∑ y, ∑ u, ((v y * w u : ℝ):ℂ) * Clone.term q (Pi.single u 1 + Pi.single y 1)
        (Pi.single x 1 + Pi.single x 1) z := by
    funext z
    rw [legs,legs,Finset.sum_mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← mark₂]
    push_cast
    ring
  have hc (y u : I) : Continuous fun z => ((v y * w u : ℝ):ℂ) *
      Clone.term q (Pi.single u 1 + Pi.single y 1) (Pi.single x 1 + Pi.single x 1) z :=
    continuous_const.mul (Clone.term q _ _).continuous
  rw [he,average_sum g _ fun y => continuous_finsetSum _ fun u _ => hc y u,cross,
    mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [average_sum g _ fun u => hc y u]
  exact Finset.sum_congr rfl fun u _ => by
    rw [average_term,Complex.ofReal_re,Sector.residual_pair g hq]

/-- Readings with a charge different from zero vanish, also with a complex factor. -/
theorem average_free (c : ℂ) (q : I → ℝ) (x : I) {k : ℕ} (hk : k ≠ 0) :
    average g q (fun z => c * conj (Clone.amplitude q z x) ^ k) = 0 := by
  have ht (z : I → Circle) : conj (Clone.amplitude q z x) ^ k =
      Clone.term q 0 (k • Pi.single x 1) z := by
    clear hk
    induction k with
    | zero => rw [pow_zero,zero_smul,Clone.term_zero]
    | succ k ih =>
      have h := Clone.term_right q 0 (k • Pi.single x 1) z x
      rw [Clone.single] at h
      rw [add_smul,one_smul,h,← ih,pow_succ']
  simp only [ht]
  rw [average_term,unbalanced g (by
    simp only [Pi.zero_apply,Finset.sum_const_zero,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,
      count_single,mul_one]
    exact hk.symm),mul_zero]

/-- One leg against a double mark also vanishes. -/
theorem average_odd (c : ℂ) (q v : I → ℝ) (x : I) :
    average g q (fun z => c * (conj (Clone.amplitude q z x) ^ 2 * legs q v z)) = 0 := by
  have he : (fun z => c * (conj (Clone.amplitude q z x) ^ 2 * legs q v z)) = fun z =>
      ∑ y, (c * v y) * Clone.term q (Pi.single y 1) (Pi.single x 1 + Pi.single x 1) z := by
    funext z
    have h (y : I) : Clone.term q (Pi.single y 1) (Pi.single x 1 + Pi.single x 1) z =
        conj (Clone.amplitude q z x) ^ 2 * Clone.amplitude q z y := by
      have h₂ := Clone.term_right q (Pi.single y 1) (Pi.single x 1) z x
      rw [Clone.single] at h₂
      rw [h₂,← mark y x z]
      ring
    simp only [legs,Finset.mul_sum,h]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hc (y : I) : Continuous fun z => (c * (v y:ℂ)) *
      Clone.term q (Pi.single y 1) (Pi.single x 1 + Pi.single x 1) z :=
    (continuous_const (y := c * (v y:ℂ))).mul (Clone.term q (Pi.single y 1) _).continuous
  rw [he,average_sum g _ hc]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hz : ∑ i, (Pi.single y 1 : I → ℕ) i ≠ ∑ i, (Pi.single x 1 + Pi.single x 1 : I → ℕ) i := by
    simp only [Pi.add_apply,Finset.sum_add_distrib,count_single]
    norm_num
  rw [average_term,unbalanced g hz,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
