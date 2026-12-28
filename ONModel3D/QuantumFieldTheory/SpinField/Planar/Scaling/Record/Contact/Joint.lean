module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Word

/-! The two independent ordinary bridges with the same window.
Only bounded counts are converted from extended to real weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open Thermal.Length
open scoped ENNReal

variable {β : ℝ} {N j : ℕ} {f g : Leg N → Leg N → ℕ}

/-- A bounded lattice count on a pair of bridge words. -/
@[expose] def Bounded (f : Leg N → Leg N → ℕ) : Prop :=
  ∃ K : ℕ, ∀ u v, f u v ≤ K

@[expose] noncomputable def pair (hb : 0 ≤ β) (j : ℕ) (f : Leg N → Leg N → ℕ) :=
  ∑' u, ∑' v, (f u v : ℝ≥0∞) * (weight hb j u * weight hb j v)

@[expose] noncomputable def mean (hb : 0 ≤ β) (j : ℕ) (f : Leg N → Leg N → ℕ) :=
  (pair hb j f).toReal / ((window j).card : ℝ)^2

theorem mean_nonneg (hb : 0 ≤ β) (j : ℕ) (f : Leg N → Leg N → ℕ) :
    0 ≤ mean hb j f := div_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

private theorem pair_le (hb : 0 ≤ β) (j : ℕ) (h : ∀ u v, f u v ≤ g u v) :
    pair hb j f ≤ pair hb j g :=
  tsum_le_tsum fun u => tsum_le_tsum fun v => mul_le_mul_left (Nat.cast_le.mpr (h u v)) _

theorem pair_finite (hb : 0 ≤ β) (j : ℕ) (hf : Bounded f) : pair hb j f ≠ ⊤ := by
  obtain ⟨K,hK⟩ := hf
  refine ne_of_lt ((pair_le hb j (g := fun _ _ => K) hK).trans_lt ?_)
  simp only [pair,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top
    (lt_top_iff_ne_top.mpr (weight_finite hb N j)) (lt_top_iff_ne_top.mpr (weight_finite hb N j)))

theorem mean_le (hb : 0 ≤ β) (j : ℕ) (hg : Bounded g) (h : ∀ u v, f u v ≤ g u v) :
    mean hb j f ≤ mean hb j g :=
  div_le_div_of_nonneg_right (ENNReal.toReal_mono (pair_finite hb j hg)
    (pair_le hb j h)) (sq_nonneg _)

theorem mean_add (hb : 0 ≤ β) (j : ℕ) (hf : Bounded f) (hg : Bounded g) :
    mean hb j (fun u v => f u v + g u v) = mean hb j f + mean hb j g := by
  unfold mean
  rw [show pair hb j (fun u v => f u v + g u v) = pair hb j f + pair hb j g by
    simp only [pair,Nat.cast_add,add_mul,tsum_add]]
  rw [ENNReal.toReal_add (pair_finite hb j hf) (pair_finite hb j hg),add_div]

theorem mean_sum (hb : 0 ≤ β) (j : ℕ) (Z : Finset Site)
    (F : Site → Leg N → Leg N → ℕ) (hF : ∀ z, Bounded (F z)) :
    mean hb j (fun u v => ∑ z ∈ Z, F z u v) = ∑ z ∈ Z, mean hb j (F z) := by
  unfold mean
  rw [show pair hb j (fun u v => ∑ z ∈ Z, F z u v) = ∑ z ∈ Z, pair hb j (F z) by
    simp only [pair,Nat.cast_sum,Finset.sum_mul,
      Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]]
  rw [ENNReal.toReal_sum (fun z _ => pair_finite hb j (hF z)),Finset.sum_div]

/-- Independence is used at a single fixed center, before summation. -/
theorem mean_product (hb : 0 ≤ β) (a A : ℝ) (N j t : ℕ) (z : Site) :
    mean hb j (fun u v : Leg N => visit a A j t z u * visit a A j t z v) =
      meanHit hb a A N t j z ^ 2 := by
  rw [← read_mean,div_pow,← ENNReal.toReal_pow]
  unfold mean pair
  congr 2
  rw [sq,← ENNReal.tsum_mul_right]
  refine tsum_congr fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun v => by rw [Nat.cast_mul,mul_mul_mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
