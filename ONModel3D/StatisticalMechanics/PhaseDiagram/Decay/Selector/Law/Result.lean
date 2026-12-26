module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law.Transfer

/-! The finite circle data used by the selector. It suffices to realize one polynomial
and finitely many moments at a time, with the two sides measured on the same circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law

open Finset MeasureTheory Filter
open Polynomial
open scoped Classical ENNReal Topology

variable {B C T κ η : ℝ} {k J : ℕ} {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω}
  {Y : Ω → Fin k → ℝ}

/-- The data at one polynomial test and one choice of precision. -/
def Realizes (C T B κ η : ℝ) (J : ℕ) (P : MvPolynomial (Fin k) ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (m : Measure Ω) (_ : IsFiniteMeasure m)
    (Y Y' : Ω → Fin k → ℝ), Sample B J m Y ∧ Sample B J m Y' ∧
      T - η ≤ m.real Set.univ ∧ ∫ ω, weight κ (Y ω) ∂m ≤ C + η ∧ Lower C η m Y Y' P

theorem Sample.mass (hk : 0 < k) (h : Sample B J m Y) : m.real Set.univ ≤ B := by
  simpa using (h.moment ⟨0, hk⟩ (Nat.zero_le J)).2

/-- Choose versions of the weights with the required bounds everywhere. -/
theorem Sample.version (hk : 0 < k) (hκ : 0 < κ) (h : Sample B J m Y) :
    ∃ q : Ω → ℝ, Measurable q ∧ (∀ ω, q ω ∈ Set.Ioc 0 κ⁻¹) ∧
      q =ᵐ[m] (fun ω => weight κ (Y ω)) := by
  let A := {ω | ∀ i, 0 ≤ Y ω i}
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (h.meas i)
  refine ⟨A.piecewise (fun ω => weight κ (Y ω)) fun _ => κ⁻¹,
    (measurable_weight κ h.meas).piecewise hA measurable_const, fun ω => ?_,
    h.half.mono fun _ hω => Set.piecewise_eq_of_mem A _ _ hω⟩
  by_cases hω : ω ∈ A
  · rw [Set.piecewise_eq_of_mem A _ _ hω]
    exact weight_mem hk hκ hω
  · rw [Set.piecewise_eq_of_notMem A _ _ hω]
    exact ⟨by positivity, le_rfl⟩

/-- A successful polynomial trial yields the concentration evidence. -/
theorem evidence (hB : 2 ≤ B) (hC : 0 ≤ C) (hκ : 0 < κ) (hκ' : κ < 1) (hη : 0 < η)
    (h : ∀ k J : ℕ, 0 < k → 1 ≤ J → ∀ P : MvPolynomial (Fin k) ℝ, Realizes C T B κ (η / 2) J P)
    (p : ℝ[X]) : Evidence C T (B ^ 2 + B + C) κ η p := by
  obtain ⟨k, J, P, hk, hJ, hp⟩ := exists_test p hκ hB hC hη
  obtain ⟨Ω, _, m, _, Y, Y', hy, hy', ht, hu, hl⟩ := h k J hk hJ P
  have hm := hy.mass hk
  have h1 := hp Ω m Y Y' hm hy hy' hl
  obtain ⟨q, hq, hq1, hq2⟩ := hy.version hk hκ
  obtain ⟨q', hq', hq1', hq2'⟩ := hy'.version hk hκ
  obtain ⟨hi, hinv⟩ := hy.inverse hk hκ hκ'.le hJ hm
  have he : (fun ω => (q ω)⁻¹) =ᵐ[m] (fun ω => (weight κ (Y ω))⁻¹) :=
    hq2.mono fun _ hω => congrArg Inv.inv hω
  refine ⟨Ω, inferInstance, m, inferInstance, q, q', hq, hq', hq1,
    fun ω => ⟨(hq1' ω).1.le, (hq1' ω).2⟩, ?_, ?_, hi.congr he.symm, ?_, ?_, ?_⟩
  · rw [integral_congr_ae hq2]
    linarith
  · refine h1.trans_eq (integral_congr_ae ?_)
    filter_upwards [hq2, hq2'] with ω hω hω'
    rw [hω, hω']
  · rw [integral_congr_ae he]
    linarith
  · nlinarith
  · linarith

/-- The finite trials force the excess of the two-mark mass to vanish. -/
theorem mass_le (hB : 2 ≤ B) (hC : 0 ≤ C)
    (h : ∀ κ η : ℝ, 0 < κ → κ < 1 → 0 < η → ∀ k J : ℕ, 0 < k → 1 ≤ J →
      ∀ P : MvPolynomial (Fin k) ℝ, Realizes C T B κ η J P) : T ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := excess_le (C := fun _ => C) (T := fun _ => T) (B := B ^ 2 + B + C)
    (by nlinarith) (fun _ => ⟨hC, by nlinarith⟩)
    (fun κ η hκ hκ' hη p => .of_forall fun _ => evidence hB hC hκ hκ' hη
      (h κ _ hκ hκ' (half_pos hη)) p) hε
  exact h1.exists.choose_spec

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Law
end
