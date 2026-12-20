module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Unique
import Mathlib.Order.LiminfLimsup

/-! The finite-box second moment argument only needs a zero lower limit
of the pair averages. No convergence of the entire sequence is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {G : Site → ℝ}

theorem pairAverage_le_one (hG : ∀ z, G z ≤ 1) (S : Finset Site) :
    pairAverage G S ≤ 1 := by
  by_cases hs : S.Nonempty
  · have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    rw [pairAverage,div_le_iff₀ (sq_pos_of_pos hc),one_mul]
    have hu : (∑ x ∈ S, ∑ y ∈ S, G (y-x)) ≤ ∑ _x ∈ S, ∑ _y ∈ S, (1 : ℝ) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hG (y-x)
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,sq] using hu
  · simp [pairAverage,Finset.not_nonempty_iff_eq_empty.mp hs]

theorem le_liminf_pairAverage {a : ℝ} (hG : ∀ z, G z ≤ 1)
    (h : ∀ S : Finset Site, S.Nonempty → a ≤ pairAverage G S) :
    a ≤ liminf (fun r => pairAverage G (box r)) atTop := by
  apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (fun r => pairAverage_le_one hG (box r)))
  filter_upwards [eventually_subset_box {0}] with r hr
  exact h _ ⟨0,hr (Finset.mem_singleton_self _)⟩

theorem measure_eq_zero_of_liminf_pairAverage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Site → Set Ω} {p : ℝ}
    (hA : ∀ x, MeasurableSet (A x)) (hp : ∀ x, μ.real (A x) = p) (h0 : G 0 = 1)
    (hG : ∀ z, G z ≤ 1) (h : ∀ x y, x ≠ y → μ.real (A x ∩ A y) ≤ 2 * G (y-x))
    (hg : liminf (fun r => pairAverage G (box r)) atTop = 0) (x : Site) : μ (A x) = 0 := by
  have hu := le_liminf_pairAverage (a := p^2/2) hG (fun S hs =>
    (div_le_iff₀ zero_lt_two).mpr (by rw [mul_comm]; exact sq_le_pairAverage hA hp h0 h hs))
  rw [hg] at hu
  apply (measureReal_eq_zero_iff).mp
  rw [hp]
  exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
