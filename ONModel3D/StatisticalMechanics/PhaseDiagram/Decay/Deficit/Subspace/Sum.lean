module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Factor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Insert.Integral

/-! Multilinearity of cumulants and Appell tables from independent weighted sums over the labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Table.Partition
open Table.Moment (Bounded)
open Mirror (weighted UsesLabels weighted_expo sample_univ)

variable {J V Ω : Type} [DecidableEq J] [Fintype J] [Zero V]
    (S : J → Finset V) (w : J → V → ℝ) (Q : J → V → Ω → ℝ)

/-- A different finite linear combination in each slot. -/
def combine (i : J) (σ : Ω) := ∑ y ∈ S i, w i y * Q i y σ

omit [DecidableEq J] [Fintype J] [Zero V] in
theorem uses_single (σ : Ω) :
    UsesLabels (fun z => single fun i => Q i (z i) σ) := by
  intro A x y h
  simp only [single]
  split
  · exact prod_congr rfl fun i hi => by rw [h i hi]
  · rfl

omit [Fintype J] [Zero V] in
theorem uses_cumul (E : (Ω → ℝ) → ℝ) :
    UsesLabels (fun z => cumul E fun i => Q i (z i)) := by
  intro A x y h
  simp only [cumul_apply, Tensor.cumulant]
  refine sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun B hB =>
    congrArg E (funext fun σ => prod_congr rfl fun i hi => ?_))
  rw [h i (π.subset hB hi)]

theorem weighted_single (σ : Ω) :
    weighted S w (fun z => single fun i => Q i (z i) σ) =
      single (fun i => combine S w Q i σ) := by
  ext A
  by_cases h : #A = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    simp only [weighted, Mirror.Insert.sum_one, single, card_singleton, ite_true,
      prod_singleton, Function.update_self, combine]
  · simp [weighted, single, h]

theorem weighted_power (σ : Ω) :
    weighted S w (fun z => power fun i => Q i (z i) σ) =
      power (fun i => combine S w Q i σ) := by
  simp only [power_eq]
  rw [weighted_expo (uses_single Q σ), weighted_single]

variable [MeasurableSpace Ω] {E : (Ω → ℝ) → ℝ} {Q}

theorem weighted_moment (hE : Expectation E) (hQ : ∀ i y, Bounded (Q i y)) :
    weighted S w (fun z => moment E fun i => Q i (z i)) = moment E (combine S w Q) := by
  ext A
  change (∑ z ∈ Mirror.sample S A, (∏ i ∈ A, w i (z i)) *
    E (fun σ => ∏ i ∈ A, Q i (z i) σ)) = _
  rw [← hE.sum_smul (Mirror.sample S A) _ (fun z σ => ∏ i ∈ A, Q i (z i) σ)
    (fun z _ => Bounded.prod A fun i => hQ i (z i))]
  exact congrArg E (funext fun σ => congrFun (weighted_power S w Q σ) A)

theorem weighted_cumul (hE : Expectation E) (h₁ : E (fun _ => 1) = 1)
    (hQ : ∀ i y, Bounded (Q i y)) {A : Finset J} (hA : A.Nonempty) :
    Tensor.cumulant E (combine S w Q) A =
      weighted S w (fun z => cumul E fun i => Q i (z i)) A := by
  refine cumulant_unique h₁ _ ?_ hA
  rw [← weighted_expo (uses_cumul Q E)]
  simp only [expo_cumulant h₁]
  exact weighted_moment S w hE hQ

theorem cumulant_sum [Nonempty J] (hE : Expectation E) (h₁ : E (fun _ => 1) = 1)
    (hQ : ∀ i y, Bounded (Q i y)) :
    Tensor.cumulant E (combine S w Q) univ =
      ∑ z ∈ Fintype.piFinset S, (∏ i, w i (z i)) *
        Tensor.cumulant E (fun i => Q i (z i)) univ := by
  rw [weighted_cumul S w hE h₁ hQ univ_nonempty, weighted, sample_univ]
  rfl

theorem weighted_wick (hE : Expectation E) (h₁ : E (fun _ => 1) = 1)
    (hQ : ∀ i y, Bounded (Q i y)) (σ : Ω) :
    weighted S w (fun z => wick (cumul E fun i => Q i (z i)) (fun i => Q i (z i) σ)) =
      wick (cumul E (combine S w Q)) (fun i => combine S w Q i σ) := by
  let H : (J → V) → Series J ℝ :=
    fun z => single (fun i => Q i (z i) σ) - cumul E (fun i => Q i (z i))
  have hh : UsesLabels H := by
    intro A x y h
    simp only [H, Series.sub_apply, uses_single Q σ _ x y h, uses_cumul Q E _ x y h]
  simp only [wick_eq]
  rw [weighted_expo hh]
  ext B
  refine expo_congr fun A _ hA => ?_
  rw [Series.sub_apply, ← weighted_single, cumul_apply, weighted_cumul S w hE h₁ hQ hA]
  simp only [H, weighted, Series.sub_apply, mul_sub, sum_sub_distrib]

theorem appell_sum (hE : Expectation E) (h₁ : E (fun _ => 1) = 1)
    (hQ : ∀ i y, Bounded (Q i y)) (σ : Ω) :
    Tensor.appell E (combine S w Q) id σ =
      ∑ z ∈ Fintype.piFinset S, (∏ i, w i (z i)) *
        Tensor.appell E (fun i => Q i (z i)) id σ := by
  have h := congrFun (weighted_wick S w hE h₁ hQ σ) univ
  rw [weighted, sample_univ] at h
  simp only [Tensor.appell, corrected_eq, id_eq]
  exact h.symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
