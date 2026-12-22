module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Decay
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-! Sum the reciprocal cube in the two transverse directions. A fixed finite core uses the near price and the rest costs an arbitrarily small fraction of the decay constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction

open MeasureTheory ProbabilityTheory QFTInfra.LatticeMaximalCorrelation
open Filter
open scoped Topology
variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
    [IsProbabilityMeasure μ] {F G H : Configuration S → ℝ} {n : Normal}
    {a b x y z : QFTInfra.LatticeMaximalCorrelation.Site}
    {d r l J t N D : ℕ} {i j k : Fin 3} {M C K : ℝ}
    {X : QFTInfra.LatticeMaximalCorrelation.Site → (Configuration S → ℝ) → Prop}

abbrev Plane := Fin 2 → ℤ
def tail (p : Plane) := ‖p‖ ^ (-(3:ℝ))
def SmallTail (A ε : ℝ) : Prop :=
  ∀ (C M : ℝ), 0 ≤ C → 0 ≤ M → ∀ (ι : Type) (T : Finset ι) (f : ι → Plane),
    Function.Injective f → ∀ g : ι → ℝ, (∀ j, g j ≤ 4*C) →
    (∀ j, f j ≠ 0 → g j ≤ 2*M * tail (f j)) →
    (∑ j ∈ T, g j) ≤ A*C + ε*M

theorem small_tail {ε : ℝ} (he : 0 < ε) : ∃ A : ℝ, 0 < A ∧ SmallTail A ε := by
  classical
  have hs : Summable tail := EisensteinSeries.summable_one_div_norm_rpow (by norm_num : (2:ℝ)<3)
  have hn (p : Plane) : 0 ≤ tail p := by unfold tail; positivity
  obtain ⟨P,hP,h₀⟩ := ((hs.hasSum.eventually
    (lt_mem_nhds (sub_lt_self (∑' p, tail p) (half_pos he)))).and
      (eventually_ge_atTop ({0} : Finset Plane))).exists
  have hzero : (0:Plane) ∈ P := h₀ (Finset.mem_singleton_self _)
  have hpos : 0 < P.card := Finset.card_pos.mpr ⟨0,hzero⟩
  refine ⟨(P.card:ℝ)*4,by positivity,fun C M hc hm ι T f hf g hg ht => ?_⟩
  let I := T.filter fun j => f j ∈ P
  let U := T.filter fun j => f j ∉ P
  have hcard : I.card ≤ P.card :=
    Finset.card_le_card_of_injOn f (fun j hj => (Finset.mem_filter.mp hj).2) hf.injOn
  have hD : Disjoint P (U.image f) := by
    refine Finset.disjoint_left.mpr fun x hx h => ?_
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hj).2 hx
  have hu := hs.sum_le_tsum (P ∪ U.image f) (fun i _ => hn i)
  rw [Finset.sum_union hD,Finset.sum_image hf.injOn] at hu
  have hh : (∑ j ∈ U, tail (f j)) ≤ ε/2 := by linarith only [hP,hu]
  rw [← Finset.sum_filter_add_sum_filter_not T (fun j => f j ∈ P)]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum (s := I) fun j _ => hg j).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  refine (Finset.sum_le_sum (s := U) fun j hj =>
    ht j (fun h => (Finset.mem_filter.mp hj).2 (h.symm ▸ hzero))).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*M)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction
end
