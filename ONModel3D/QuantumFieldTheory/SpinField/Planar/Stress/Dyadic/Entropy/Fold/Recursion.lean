module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Move

/-!
# Elimination of the three face pairs

The exponent fed to the four-step translation is half of the exponent
available after reflection. Enlarging the other constant absorbs both
the reflected norm and the bounded interpolation factor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold

open Critical Filter NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram WallGate Move
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {f : Observable}
  {K T : Type} {L J n m k d : ℕ} {i : Fin 3} {v : Site}

open Real (exp)

def Estimate (ν : ProbabilityMeasure (SpinConfiguration 2)) (d L : ℕ) (K : Type)
    [Fintype K] : Prop :=
  ∃ a B : ℝ, 0 < a ∧ a ≤ 1 ∧ 0 < B ∧ ∀ n k m, Scale n k m →
    ∀ P : Family (Panel K d), Shape P L n k m →
      ∀ f, Test n f → ∀ H : ℝ, 0 ≤ H → H ≤ n →
        (∫ σ, f σ ∂ν.toMeasure) ≤ exp (-H) →
        P.mean ν f ≤ exp (B * ((n : ℝ)/m)^2 - a * rate d n m * H)

theorem empty (ν : ProbabilityMeasure (SpinConfiguration 2)) (L : ℕ) (K : Type)
    [Fintype K] : Estimate ν 3 L K := by
  refine ⟨1,1,one_pos,le_rfl,one_pos,?_⟩
  intro n k m _ P _ f _ H _ _ h
  have : IsEmpty (Panel K 3) :=
    ⟨fun t => by have := t.2.1.property; omega⟩
  have he (σ : SpinConfiguration 2) : P.value ν σ = 1 :=
    Fintype.prod_empty _
  simp only [Family.mean, he, mul_one]
  exact h.trans (Real.exp_le_exp.mpr (by change _ ≤ _ - 1*1*H; linarith [sq_nonneg ((n:ℝ)/m)]))

theorem prior (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (i : Fin 3) (K : Type) [Fintype K] (hL : 4 ≤ L)
    (hnext : Estimate ν (i.val+1) (L+8) (K ⊕ K)) :
    Estimate ν i.val L K := by
  obtain ⟨a, D, ha, ha', hD, hsuc⟩ := hnext
  obtain ⟨U, hU, endpt⟩ := terminal hν ht K L
  obtain ⟨c, C, hc, hC, move⟩ := four_bound hν ht K (K ⊕ Panel K (i.val+1)) L 2
  refine ⟨min 1 (c*a/32), C+(C+U+D), lt_min one_pos (by positivity),
    min_le_left _ _, by positivity, ?_⟩
  intro n k m h P form f hf H hH hHn hread
  have hbound := hsuc n k m h _ (form.merge h) f hf H hH hHn hread
  have hgap : gap n m i ≤ n := by have := h.gap_le i; omega
  have hrate := rate_nonneg (i.val+1) n m
  let A := ((n : ℝ)/m)^2
  let J := a * rate (i.val+1) n m * H
  have hJ : 0 ≤ J := mul_nonneg (mul_nonneg ha.le hrate) hH
  have hcap : J ≤ H :=
    mul_le_of_le_one_left hH ((mul_le_of_le_one_left hrate ha').trans (h.rate_le _))
  have hM : exp (C*A) ≤ exp ((C+U+D)*A) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hU,hD]) (sq_nonneg _))
  apply step_cost (i := i) h hc hC ha hH
  rw [mean_eq_start]
  refine (le_abs_self _).trans (move n m (gap n m i) h.wide (h.gap_ge i) hgap
    i _ (h.top_le i hL) _ _ (good_end form.good true) form.high _ _
    (good_fixed form.good) (form.fixed h) f hf (h.box_top i)
    _ (J / 2) hM (by positivity) ((half_le_self hJ).trans (hcap.trans hHn)) ?_)
  intro v hv hd
  have he := (endpt n k m h i P form f hf v hv hd).trans
    (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le)
  exact terminal_cost he hU.le hD.le hC.le (sq_nonneg _)

/-- The indexing family is doubled at each reflection. -/
theorem all (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    Estimate ν 0 5 Unit := by
  apply prior hν ht 0 Unit (by decide)
  apply prior hν ht 1 _ (by decide)
  apply prior hν ht 2 _ (by decide)
  exact empty _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse.Fold
end
