module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Law

/-! Restrict a finite current to an arbitrary list of distinct arrows by
extending the factorial orders by zero outside that list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

variable {B D I E : Type}

def pad (j : B ↪ D) (k : B → ℕ) : D → ℕ := Function.extend j k 0

theorem pad_apply (j : B ↪ D) (k : B → ℕ) (b : B) : pad j k (j b) = k b :=
  j.injective.extend_apply k 0 b

theorem pad_zero (j : B ↪ D) (k : B → ℕ) {d : D} (hd : d ∉ Set.range j) : pad j k d = 0 :=
  Function.extend_apply' (f := j) k (0 : D → ℕ) d hd

variable [Fintype B] [Fintype D]

theorem prod_pad {M : Type*} [CommMonoid M] (j : B ↪ D) (k : B → ℕ) (F : D → ℕ → M)
    (hf : ∀ d, F d 0 = 1) : ∏ d, F d (pad j k d) = ∏ b, F (j b) (k b) := by
  have h (d : D) (_ : d ∈ Finset.univ) (hn : d ∉ Finset.univ.map j) :
      F d (pad j k d) = 1 := by
    rw [pad_zero j k (fun ⟨b,hb⟩ => hn (Finset.mem_map.mpr ⟨b,Finset.mem_univ _,hb⟩)),hf]
  rw [← Finset.prod_subset (Finset.subset_univ _) h,Finset.prod_map]
  simp only [pad_apply]

theorem falling_pad (j : B ↪ D) (m : D → ℕ) (k : B → ℕ) :
    falling m (pad j k) = falling (m ∘ j) k :=
  prod_pad j k (fun d n => ((m d).descFactorial n : ℝ)) (fun _ => by simp)

theorem ratePower_pad (j : B ↪ D) (A : D → ℝ) (k : B → ℕ) :
    ratePower A (pad j k) = ratePower (A ∘ j) k :=
  prod_pad j k (fun d n => A d ^ n) (fun _ => pow_zero _)

theorem monomial_pad (j : B ↪ D) (q : D → Charge I) (k : B → ℕ) :
    monomial q (pad j k) = monomial (q ∘ j) k :=
  prod_pad j k (fun d n => q d ^ n) (fun _ => pow_zero _)

variable [Fintype I] [Fintype E] {A : E → ℝ}

theorem law_falling_restrict (q : E → Charge I) (ha : ∀ e, 0 ≤ A e)
    (j : B ↪ Arrow E) (k : B → ℕ) :
    Integrable (fun m => falling (m ∘ j) k) (law q ha).toMeasure ∧
      (∫ m, falling (m ∘ j) k ∂(law q ha).toMeasure) =
        ratePower (rate A ∘ j) k * fourier q A (monomial (direction q ∘ j) k) := by
  simpa only [falling_pad,ratePower_pad,monomial_pad] using law_falling q ha (pad j k)

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
