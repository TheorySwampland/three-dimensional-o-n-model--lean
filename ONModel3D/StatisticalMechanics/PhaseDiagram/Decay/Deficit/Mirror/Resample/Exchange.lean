module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mark

/-! Changing variables in a finite signed sum. The two maps are inverse on every summand of nonzero weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample

open Finset

theorem exchange {Ω Ξ : Type} (U : Finset Ω) (V : Finset Ξ) (C : Ω → ℝ) (a : Ξ → ℝ)
    (pack : Ω → Ξ) (unpack : Ξ → Ω)
    (h₁ : ∀ z ∈ U, C z ≠ 0 → pack z ∈ V ∧ unpack (pack z) = z)
    (h₂ : ∀ u ∈ V, a u ≠ 0 → unpack u ∈ U ∧ pack (unpack u) = u)
    (hc : ∀ u ∈ V, C (unpack u) = a u) (F : Ω → ℝ) :
    ∑ z ∈ U, C z * F z = ∑ u ∈ V, a u * F (unpack u) := by
  have eq₁ : ∑ z ∈ U, C z * F z = ∑ z ∈ U with C z ≠ 0, C z * F z := by
    symm
    refine sum_subset (filter_subset _ _) fun z hz he => ?_
    rw [show C z = 0 from by_contra fun h => he (mem_filter.2 ⟨hz,h⟩),zero_mul]
  have eq₂ : ∑ u ∈ V, a u * F (unpack u) = ∑ u ∈ V with a u ≠ 0, a u * F (unpack u) := by
    symm
    refine sum_subset (filter_subset _ _) fun u hu he => ?_
    rw [show a u = 0 from by_contra fun h => he (mem_filter.2 ⟨hu,h⟩),zero_mul]
  rw [eq₁,eq₂]
  have hh (z) (hz : z ∈ U.filter fun z => C z ≠ 0) := h₁ z (mem_filter.1 hz).1 (mem_filter.1 hz).2
  have hq (u) (hu : u ∈ V.filter fun u => a u ≠ 0) := h₂ u (mem_filter.1 hu).1 (mem_filter.1 hu).2
  refine sum_nbij' pack unpack ?_ ?_ (fun z hz => (hh z hz).2) (fun u hu => (hq u hu).2) ?_
  · intro z hz
    obtain ⟨he,hr⟩ := hh z hz
    exact mem_filter.2 ⟨he,by rw [← hc _ he,hr]; exact (mem_filter.1 hz).2⟩
  · intro u hu
    exact mem_filter.2 ⟨(hq _ hu).1,by rw [hc _ (mem_filter.1 hu).1]; exact (mem_filter.1 hu).2⟩
  · intro z hz
    rw [← hc _ (hh z hz).1,(hh z hz).2]

theorem split_sum {Ω Ξ : Type} (U V : Finset Ω) (S : Finset Ξ)
    (C W : Ω → ℝ) (w : Ω → Ξ → ℝ) (pin : Ω → Ω) (read : Ω → Ξ) (move : Ω → Ξ → Ω)
    (hp : ∀ z ∈ U, C z ≠ 0 → pin z ∈ V ∧ read z ∈ S ∧ move (pin z) (read z) = z)
    (hm : ∀ z ∈ V, ∀ u ∈ S, W z * w z u ≠ 0 →
      move z u ∈ U ∧ pin (move z u) = z ∧ read (move z u) = u)
    (hc : ∀ z ∈ V, ∀ u ∈ S, C (move z u) = W z * w z u) (F : Ω → ℝ) :
    ∑ z ∈ U, C z * F z = ∑ z ∈ V, W z * ∑ u ∈ S, w z u * F (move z u) := by
  simp only [mul_sum,← mul_assoc]
  rw [← sum_product']
  refine exchange U _ C _ (fun z => (pin z,read z)) (fun p => move p.1 p.2) ?_ ?_ ?_ F
  · intro z hz he
    obtain ⟨h₁,h₂,h₃⟩ := hp _ hz he
    exact ⟨mem_product.2 ⟨h₁,h₂⟩,h₃⟩
  · rintro ⟨z,u⟩ hu he
    obtain ⟨h₁,h₂,h₃⟩ := hm _ (mem_product.1 hu).1 _ (mem_product.1 hu).2 he
    exact ⟨h₁,Prod.ext h₂ h₃⟩
  · exact fun _ hu => hc _ (mem_product.1 hu).1 _ (mem_product.1 hu).2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample
end
