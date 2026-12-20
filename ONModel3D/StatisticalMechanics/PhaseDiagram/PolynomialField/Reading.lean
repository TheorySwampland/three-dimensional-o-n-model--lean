module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Polynomial

/-! Single-site polynomial readings in embedding/polynomial.md, lines 83–106,
and longitudinal-zero/short.md, lines 1–18. The algebra of continuous
coordinate functions supplies domination for each such reading. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open scoped InnerProductSpace

variable {N : ℕ+}

def IsPolynomial (Q : Spin N → ℝ) : Prop :=
  ∃ F : C(Spin N,ℝ), (∀ v, F v = Q v) ∧ F ∈ Algebra.adjoin ℝ (Set.range (spinCoordinate N))

namespace IsPolynomial

variable {Q R : Spin N → ℝ}

theorem congr (h : IsPolynomial Q) (he : ∀ v, Q v = R v) : IsPolynomial R :=
  funext he ▸ h

theorem continuous (h : IsPolynomial Q) : Continuous Q := by
  obtain ⟨F,hF,_⟩ := h
  rw [← show ⇑F = Q from funext hF]
  exact F.continuous

theorem dominated (h : IsPolynomial Q) {β : ℝ} (hβ : 0 < β) : Dominated β Q := by
  obtain ⟨F,hF,hm⟩ := h
  rw [← show ⇑F = Q from funext hF]
  exact dominated_polynomial hβ hm

theorem const (c : ℝ) : IsPolynomial (fun _ : Spin N => c) :=
  ⟨c • (1 : C(Spin N,ℝ)), fun v => by
    rw [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one],
    Subalgebra.smul_mem _ (Subalgebra.one_mem _) c⟩

theorem coordinate (i : Fin N) : IsPolynomial (fun v : Spin N => v.val i) :=
  ⟨spinCoordinate N i, fun _ => rfl, Algebra.subset_adjoin (Set.mem_range_self i)⟩

theorem add (h : IsPolynomial Q) (h' : IsPolynomial R) :
    IsPolynomial (fun v => Q v + R v) := by
  obtain ⟨F,hF,hf⟩ := h
  obtain ⟨G,hG,hg⟩ := h'
  exact ⟨F + G, fun v => by rw [ContinuousMap.add_apply,hF,hG], add_mem hf hg⟩

theorem sub (h : IsPolynomial Q) (h' : IsPolynomial R) :
    IsPolynomial (fun v => Q v - R v) := by
  obtain ⟨F,hF,hf⟩ := h
  obtain ⟨G,hG,hg⟩ := h'
  exact ⟨F - G, fun v => by rw [ContinuousMap.sub_apply,hF,hG], sub_mem hf hg⟩

theorem neg (h : IsPolynomial Q) : IsPolynomial (fun v => -Q v) := by
  obtain ⟨F,hF,hf⟩ := h
  exact ⟨-F, fun v => by rw [ContinuousMap.neg_apply,hF], neg_mem hf⟩

theorem mul (h : IsPolynomial Q) (h' : IsPolynomial R) :
    IsPolynomial (fun v => Q v * R v) := by
  obtain ⟨F,hF,hf⟩ := h
  obtain ⟨G,hG,hg⟩ := h'
  exact ⟨F * G, fun v => by rw [ContinuousMap.mul_apply,hF,hG], mul_mem hf hg⟩

theorem smul (h : IsPolynomial Q) (c : ℝ) : IsPolynomial (fun v => c * Q v) :=
  (const c).mul h

theorem pow (h : IsPolynomial Q) (n : ℕ) : IsPolynomial (fun v => Q v ^ n) := by
  obtain ⟨F,hF,hf⟩ := h
  exact ⟨F ^ n, fun v => by rw [ContinuousMap.pow_apply,hF], pow_mem hf n⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Spin N → ℝ} (h : ∀ i ∈ s, IsPolynomial (f i)) :
    IsPolynomial (fun v => ∑ i ∈ s, f i v) := by
  unfold IsPolynomial at h
  choose! F hF hm using h
  refine ⟨∑ i ∈ s, F i, fun v => ?_, sum_mem hm⟩
  rw [ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun i hi => hF i hi v

theorem prod {ι : Type*} (s : Finset ι) {f : ι → Spin N → ℝ} (h : ∀ i ∈ s, IsPolynomial (f i)) :
    IsPolynomial (fun v => ∏ i ∈ s, f i v) := by
  unfold IsPolynomial at h
  choose! F hF hm using h
  refine ⟨∏ i ∈ s, F i, fun v => ?_, prod_mem hm⟩
  rw [ContinuousMap.prod_apply]
  exact Finset.prod_congr rfl fun i hi => hF i hi v

theorem inner (b : SpinSpace N) : IsPolynomial (fun v : Spin N => ⟪b,v.val⟫_ℝ) := by
  simp only [PiLp.inner_apply, Real.inner_apply]
  exact sum Finset.univ (f := fun i v => b i * v.val i) fun i _ => (coordinate i).smul (b i)

end IsPolynomial

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
