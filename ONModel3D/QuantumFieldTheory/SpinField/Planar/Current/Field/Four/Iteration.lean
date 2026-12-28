module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Shift

/-! Iterate the separated-tuple bound at a fixed dyadic subdivision.
The finite-volume threshold is taken only after the last subdivision,
at fixed original radius and field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four

open Filter NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube project)
open Trail (expectation duration ChargeBound)

variable {ν : State} {B K h : ℝ} {j k : ℕ}

def budget (ν : State) (k : ℕ) (K : ℝ) := initial ν k + 2 * separatedCost K

theorem budget_pos (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) (hK : 0 < K) :
    0 < budget ν k K := by
  have hp := amplitude_pos hν (2^k)
  unfold budget initial separatedCost
  positivity

theorem iterate (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (hB : 1 ≤ B)
    (hK : 0 < K) (hk : 0 < k)
    (ht : ∀ i : ℕ, cost k * scale ν B i ^ 4 ≤ 1/2 * scale ν B (i+k) ^ 4)
    (hq : ∀ i : ℕ, i+k ≤ j → ∀ o : Site, ∀ F : Finset Site, Fits F o (i+k) →
      ChargeBound h F (2^i) (K * price ν B (i+k) ^ 4))
    (i : ℕ) (hi : i ≤ j) (o : Site) (F : Finset Site) (hf : Fits F o i) :
    ∀ᶠ L : Side in atTop, ∀ z : Cube L,
      expectation (rotor L hh.le) (duration F (fun x => z + project L x) ^ 4) ≤
      budget ν k K * scale ν B i ^ 4 := by
  have hc := budget_pos hν k hK
  have h₁ : 0 ≤ initial ν k := by unfold initial; positivity
  have h₂ : 0 ≤ separatedCost K := by unfold separatedCost; positivity
  induction i using Nat.strong_induction_on generalizing o F with
  | ind i ih =>
    rcases le_or_gt k i with hki|hki
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' hki
      have h₃ := price_pos hν (zero_lt_one.trans_le hB) (r+k)
      have hx := Trail.all_centres hh (hq _ hi _ _ hf) (mul_pos hK (pow_pos h₃ _))
      have hy := eventually_all.mpr fun z : Fin 3 → Fin (3*2^(k+1)) =>
        ih r (by omega) (by omega) _ _ (fits_child F o r z)
      filter_upwards [hx,hy] with L hL hL' z
      refine (Trail.grid_bound (rotor L hh.le) (fun x => z + project L x) (one_le_pow₀ one_le_two)
        (by positivity) hf.subdivision (hL z)).trans ?_
      refine (add_le_add (children _ (fun u => hL' u z) hc (ht r)) (large hK hf ν B)).trans ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by unfold budget; linarith only [h₁]) (by positivity)
    · refine Eventually.of_forall fun L z => (Trail.trivial_bound (rotor L hh.le)
        (fun x => z + project L x) F).trans ((small hν hB hki.le hf).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg zero_le_two h₂))
        (by positivity)

theorem fourth (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (hK : 0 < K) (hk : 0 < k)
    (ht : ∀ i : ℕ, cost k * scale ν (excess ν h j) i ^ 4 ≤
      1/2 * scale ν (excess ν h j) (i+k) ^ 4)
    (hq : ∀ i : ℕ, i+k ≤ j → ∀ o : Site, ∀ F : Finset Site, Fits F o (i+k) →
      ChargeBound h F (2^i) (K * price ν (excess ν h j) (i+k) ^ 4)) :
    Trail.Fourth hh (box (2*2^j)) (budget ν k K * Trail.clock (2^j) h ^ 4) := by
  have he := iterate hν hh (one_le_excess hν hh j) hK hk ht hq j le_rfl _ _ (fits_box j)
  rw [scale_excess hν] at he
  intro ε hε
  filter_upwards [he] with L hL
  have hz := hL 0
  simp only [zero_add] at hz
  exact hz.trans (le_add_of_nonneg_right hε.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four
end
