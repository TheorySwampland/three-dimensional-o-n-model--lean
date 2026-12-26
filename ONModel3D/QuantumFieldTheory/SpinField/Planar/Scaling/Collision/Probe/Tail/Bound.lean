module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Bound

/-! The innermost pairs use the rough estimate. On the annulus we
use the transferred bound, extending only its nonnegative majorant
to the whole near set. The far triples need just a count. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Collision.Projection (Reading probeSites)
open NonGaussian.Harmonic.Spatial (point)

variable {W : Peak.Windows} {n : ℕ} {G : Site → Site → ℝ} {F : Reading} {M C L δ η : ℝ}

theorem PairBound.split_le (hf : PairBound W n G F M) (hg : ∀ i j, 0 ≤ G i j)
    (hδ : near W n δ ⊆ near W n η) (hC : 0 ≤ C)
    (hc : ∀ i ∈ probeSites W n, ∀ j ∈ probeSites W n,
      δ < dist (point n i) (point n j) → pair (G i j) F i j ≤ C * (G i j + 1)) :
    (∑ ij ∈ near W n η, pair (G ij.1 ij.2) F ij.1 ij.2) / (probeSites W n).card^2 ≤
      C * ((∑ ij ∈ near W n η, (G ij.1 ij.2 + 1)) / (probeSites W n).card^2) +
      M * ((∑ ij ∈ near W n δ, (G ij.1 ij.2 + 1)) / (probeSites W n).card^2) := by
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Finset.sum_sdiff hδ,Finset.mul_sum,Finset.mul_sum]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (t := near W n δ))
      (fun ij _ _ => mul_nonneg hC (add_nonneg (hg ij.1 ij.2) zero_le_one)))
    refine Finset.sum_le_sum fun ij hij => ?_
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hij
    have h := (Finset.mem_filter.mp h₁).1
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp h
    exact hc _ hi _ hj (lt_of_not_ge fun he => h₂ (Finset.mem_filter.mpr ⟨h,he⟩))
  · refine Finset.sum_le_sum fun ij hij => ?_
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
    exact hf _ hi _ hj

theorem TripleBound.average_le (hf : TripleBound W n F η L) (hL : 0 ≤ L)
    (hc : (far W n η).card ≤ (probeSites W n).card^3) :
    (∑ a ∈ far W n η, triple F a.1 a.2.1 a.2.2) / (probeSites W n).card^3 ≤ L := by
  refine div_le_of_le_mul₀ (by positivity) hL ((Finset.sum_le_sum hf).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm L]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hL

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
