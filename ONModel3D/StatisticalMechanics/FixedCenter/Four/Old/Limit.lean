module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Old.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Reload.Cauchy

/-! Pass from bounded nonnegative tests to the original test by
monotone convergence, retaining both integrability and the norm bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Old

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ β B K : ℝ}

theorem from_truncations {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hB : 0 ≤ B) (hu : ∀ n : ℕ, (∫ x, min (f x) n ∂μ) ≤ B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  let g (n : ℕ) (x : X) := min (f x) (n : ℝ)
  have hm (n : ℕ) : Measurable (g n) := hf.min measurable_const
  have hn (n : ℕ) (x : X) : 0 ≤ g n x := le_min (hp x) (Nat.cast_nonneg n)
  have hi (n : ℕ) : Integrable (g n) μ := (integrable_const (n:ℝ)).mono'
    (hm n).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (hn n x)]
      exact min_le_right _ _)
  have hs (x : X) : ENNReal.ofReal (f x) = ⨆ n : ℕ, ENNReal.ofReal (g n x) := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n,h⟩ := exists_nat_gt (f x)
    exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (min_eq_left h.le).ge)
  have hmono : Monotone (fun n x => ENNReal.ofReal (g n x)) := by
    intro i j hij x
    exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hij))
  refine Reload.of_lintegral_le hf hp hB ?_
  simp_rw [hs]
  rw [lintegral_iSup (fun n => (hm n).ennreal_ofReal) hmono]
  refine iSup_le fun n => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hn n))]
  exact ENNReal.ofReal_le_ofReal (hu n)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Old
end
