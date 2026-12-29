module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Algebra

/-! Recover the uncut coefficient from nonempty shell deletions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

private theorem restore {I : Type*} {f : Finset I → ℕ → regular hk} {k : ℕ} {U : Finset I}
    (hk' : k < U.card) (hf : ∀ n, Degree k (fun R => f R n)) :
    f ∅ = fun n => ∑ R ∈ U.powerset.erase ∅, ((-((-1:ℤ)^R.card) : ℤ) : ℝ) • f R n := by
  funext n
  have he := (hf n).alternating U hk'
  rw [← add_sum_erase _ _ (show (∅ : Finset I) ∈ U.powerset from
    mem_powerset.mpr (empty_subset _)),card_empty,pow_zero,one_smul] at he
  rw [eq_neg_of_add_eq_zero_left he,← sum_neg_distrib]
  refine sum_congr rfl fun R _ => ?_
  exact ((Int.cast_smul_eq_zsmul ℝ (-((-1:ℤ)^R.card)) (f R n)).trans
    (neg_smul ((-1:ℤ)^R.card) (f R n))).symm

theorem close_empty {I : Type*} {f g : Finset I → ℕ → regular hk} {k : ℕ} {U : Finset I}
    (hk' : k < U.card) (hf : ∀ n, Degree k (fun R => f R n))
    (hg : ∀ n, Degree k (fun R => g R n)) (h : ∀ R ⊆ U, R.Nonempty → Close (f R) (g R)) :
    Close (f ∅) (g ∅) := by
  rw [restore hk' hf,restore hk' hg]
  refine Close.sum (U.powerset.erase ∅) (fun R => ((-((-1:ℤ)^R.card) : ℤ) : ℝ) • f R)
    (fun R => ((-((-1:ℤ)^R.card) : ℤ) : ℝ) • g R) ?_
  intro R hR
  obtain ⟨hn,hs⟩ := mem_erase.mp hR
  exact (h R (mem_powerset.mp hs) (ne_empty_iff_nonempty.mp hn)).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
