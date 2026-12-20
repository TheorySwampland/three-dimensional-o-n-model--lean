module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.SignSpin

/-! Average over all signs of the projected spins. The reordering of signs
depends on the initial pattern, but the averaged function is continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Sign

variable {N : ℕ+} {Λ : Finset Site}

abbrev Assignment (Λ : Finset Site) := ↥Λ → Bool

def flipPattern (u : Spin N) (b : Assignment Λ) (η : Pattern N Λ) : Pattern N Λ :=
  fun i => flip u (b i) (η i)

def signs (u : Spin N) (η : Pattern N Λ) (b : Assignment Λ) : Pattern N Λ :=
  fun i => flip u (b i) (upper u (η i))

theorem signs_not (u : Spin N) (η : Pattern N Λ) (b : Assignment Λ) :
    signs u η (fun i => !(b i)) = rotatePattern (mirror u) Λ (signs u η b) :=
  funext fun i => flip_not u (upper u (η i)) (b i)

theorem continuous_flipPattern (u : Spin N) (b : Assignment Λ) : Continuous (flipPattern u b) := by
  apply continuous_pi
  intro i
  unfold flipPattern flip
  split
  · exact continuous_apply i
  · exact (rotateSpin _).continuous.comp (continuous_apply i)

theorem flipPattern_preserving (u : Spin N) (b : Assignment Λ) :
    MeasurePreserving (flipPattern u b) (reference N Λ) (reference N Λ) := by
  apply measurePreserving_pi (fun _ : ↥Λ => sphereLaw N) (fun _ => sphereLaw N)
    (f := fun i => flip u (b i))
  intro i
  cases b i
  · exact rotateSpin_measurePreserving _
  · exact MeasurePreserving.id _

def reorder (u : Spin N) (η : Pattern N Λ) (b : Assignment Λ) : Assignment Λ :=
  fun i => if 0 ≤ height u (η i) then b i else !(b i)

theorem reorder_involutive (u : Spin N) (η : Pattern N Λ) : Function.Involutive (reorder u η) := by
  intro b
  funext i
  by_cases h : 0 ≤ height u (η i) <;> simp [reorder,h]

theorem signs_eq (u : Spin N) (η : Pattern N Λ) (b : Assignment Λ) :
    signs u η b = flipPattern u (reorder u η b) η := by
  funext i
  by_cases h : 0 ≤ height u (η i) <;> cases hb : b i <;>
    simp [signs,upper,reorder,flipPattern,flip,h,hb,mirror_twice]

theorem sum_signs_eq (u : Spin N) (η : Pattern N Λ) (F : Pattern N Λ → ℝ) :
    ∑ b, F (signs u η b) = ∑ b, F (flipPattern u b η) := by
  simp only [signs_eq]
  exact Equiv.sum_comp (reorder_involutive u η).toPerm (fun b => F (flipPattern u b η))

theorem continuous_sum_signs (u : Spin N) {F : Pattern N Λ → ℝ} (hf : Continuous F) :
    Continuous fun η => ∑ b, F (signs u η b) := by
  simp only [sum_signs_eq]
  exact continuous_finsetSum _ fun b _ => hf.comp (continuous_flipPattern u b)

theorem integral_sum_signs (u : Spin N) {F : Pattern N Λ → ℝ} (hf : Continuous F) :
    (∫ η, ∑ b, F (signs u η b) ∂reference N Λ) =
      (Fintype.card (Assignment Λ) : ℝ) * ∫ η, F η ∂reference N Λ := by
  simp only [sum_signs_eq]
  have he (b : Assignment Λ) :
      (∫ η, F (flipPattern u b η) ∂reference N Λ) = ∫ η, F η ∂reference N Λ := by
    have hp := flipPattern_preserving u b
    exact (integral_map hp.aemeasurable hf.aestronglyMeasurable).symm.trans
      (congrArg (fun ρ => ∫ x, F x ∂ρ) hp.map_eq)
  have hi (b : Assignment Λ) : Integrable (fun η => F (flipPattern u b η)) (reference N Λ) :=
    (hf.comp (continuous_flipPattern u b)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum _ (fun b _ => hi b)]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem integral_le_of_signs (u : Spin N) {F G : Pattern N Λ → ℝ} (hf : Continuous F)
    (hg : Continuous G) (h : ∀ η, ∑ b, F (signs u η b) ≤ ∑ b, G (signs u η b)) :
    (∫ η, F η ∂reference N Λ) ≤ ∫ η, G η ∂reference N Λ := by
  have he := integral_mono (μ := reference N Λ)
    ((continuous_sum_signs u hf).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_sum_signs u hg).integrable_of_hasCompactSupport (.of_compactSpace _)) h
  rw [integral_sum_signs u hf,integral_sum_signs u hg] at he
  exact le_of_mul_le_mul_left he (Nat.cast_pos.mpr Fintype.card_pos)

end Sign

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
