module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Permutation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Cycle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Formula

/-! The permutations with one cycle through all marks: their masses add up to the integral
over the times of one bridge from a mark to itself, the last term of the circle formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set Function
open Graph.Bridge
open scoped Classical in
/-- The permutations of `S` with one cycle. -/
def wheels {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) : Finset (Equiv.Perm ι) :=
  (movers S).filter fun σ => σ.IsCycleOn (S : Set ι)

theorem mem_wheels {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {σ : Equiv.Perm ι} :
    σ ∈ wheels S ↔ σ ∈ movers S ∧ σ.IsCycleOn (S : Set ι) := by
  classical
  simp only [wheels, Finset.mem_filter]

variable {I E ι : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype ι] [LinearOrder ι]
  {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ} {q : I → ℝ} {S : Finset ι} {k l : ι}

/-- The open chains through all marks. -/
theorem wheel_chain (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (S : Finset ι) :
    ∀ k ∉ S, ∀ (z : I) (q : I → ℝ), (∀ x, 0 < q x) → q ≤ 1 →
      ((∑ σ ∈ wheels (insert k S), tour u v hJ i j x (some (z, k)) S σ q : ℝ) : ℂ) =
        1 / 2 * ∫ T, rest u v hJ i j (1 : Field I N) q T ∂worn u v hJ x S (x k) z := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro k hk z q hq hQ
    have h1 : ∑ σ ∈ wheels (insert k S), tour u v hJ i j x (some (z, k)) S σ q =
        ∑ l ∈ insert k S, ∑ τ ∈ movers S, if (Equiv.swap k l * τ).IsCycleOn (insert k S : Finset ι)
          then tour u v hJ i j x (some (z, k)) S (Equiv.swap k l * τ) q else 0 := by
      rw [wheels, Finset.sum_filter, sum_movers hk]
    rw [h1, Finset.sum_insert hk]
    have h2 : ∑ τ ∈ movers S, (if (Equiv.swap k k * τ).IsCycleOn (insert k S : Finset ι)
        then tour u v hJ i j x (some (z, k)) S (Equiv.swap k k * τ) q else 0) =
          if S = ∅ then 1 / 2 * ∫ T, left q (tour u v hJ i j x none S 1) T ∂link u v hJ (x k) z
            else 0 := by
      have h3 (τ : Equiv.Perm ι) : Equiv.swap k k * τ = τ := by
        rw [Equiv.swap_self]
        exact one_mul τ
      simp only [h3]
      by_cases hS : S = ∅
      · subst hS
        rw [movers_empty, Finset.sum_singleton, ite_eq_left rfl, ite_eq_left ((cycle_alone hk
          (by rw [movers_empty]; exact Finset.mem_singleton_self _)).mpr rfl),
          tour_close hJ x z hk (by rw [movers_empty]; exact Finset.mem_singleton_self _)]
      · rw [ite_eq_right hS]
        exact Finset.sum_eq_zero fun τ hτ => ite_eq_right fun h' => hS ((cycle_alone hk hτ).mp h')
    rw [h2]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [ite_eq_left rfl, Finset.sum_empty, add_zero, worn_empty]
      push_cast
      rw [← integral_complex_ofReal]
      refine congrArg _ (integral_congr_ae (.of_forall fun T => ?_))
      by_cases hT : T ∈ below q
      · simp only [rest, left, indicator_of_mem hT, full_one, tour_empty]
      · simp only [rest, left, indicator_of_notMem hT, Complex.ofReal_zero]
    · rw [ite_eq_right hS.ne_empty, zero_add, (rest_first (u := u) (v := v) h hJ hq hQ x hS (x k) z
        (1 : Field I N)).2, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hi : insert l (S.erase l) = S := Finset.insert_erase hl
      have h4 : ∑ τ ∈ movers S, (if (Equiv.swap k l * τ).IsCycleOn (insert k S : Finset ι)
          then tour u v hJ i j x (some (z, k)) S (Equiv.swap k l * τ) q else 0) =
            ∑ τ ∈ wheels S, ∫ T, left q (tour u v hJ i j x (some (z, l)) (S.erase l) τ) T
              ∂link u v hJ (x k) (x l) := by
        rw [wheels, Finset.sum_filter]
        refine Finset.sum_congr rfl fun τ hτ => ?_
        simp only [cycle_swap hk hl hτ, tour_step hJ x z hk hl hτ]
      rw [h4]
      have hb : ∀ r : I → ℝ, (∀ x, 0 < r x) → r ≤ 1 → ∀ σ ∈ wheels S,
          0 ≤ tour u v hJ i j x (some (z, l)) (S.erase l) σ r ∧
            tour u v hJ i j x (some (z, l)) (S.erase l) σ r ≤ ‖full u v hJ i j
              (leg (Pi.single i 1) (x l) * (leg (Pi.single i 1) z *
                pairs (plain i ι) x (S.erase l))) r‖ := fun r hr hR σ hσ => by
        have h5 := ((closed_opened (u := u) (v := v) h hJ x (S.erase l)).2 l (Finset.notMem_erase l S) z r hr hR).1
        rw [hi] at h5
        exact h5 σ (mem_wheels.mp hσ).1
      have hs := left_integrable (u := u) (v := v) h hJ hq hQ (x k) (x l)
        (fun σ _ => (measurable_tour hJ x (S.erase l)).2 z l σ) hb
      rw [← integral_finsetSum _ hs, ← integral_complex_ofReal, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [raw_nonneg (graph u v J hJ) (Pi.single (x k) 1) (Pi.single (x l) 1)] with T hT
      by_cases hb' : T ∈ below q
      · have h6 := ih _ (Finset.erase_ssubset hl) l (Finset.notMem_erase l S) z (q - T)
          (left_pos hb') ((sub_le_self _ hT).trans hQ)
        rw [hi] at h6
        simp only [left, indicator_of_mem hb']
        rw [h6]
        simp only [rest_shift hJ]
      · simp only [left, indicator_of_notMem hb', Finset.sum_const_zero, Complex.ofReal_zero]
        rw [integral_eq_zero_of_ae, mul_zero]
        filter_upwards [worn_nonneg (u := u) (v := v) hJ x (S.erase l) (x l) z] with U hU
        exact rest_zero hJ _ hb' hU

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
