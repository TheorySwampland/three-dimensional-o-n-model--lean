module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Identity

/-! The split insertion and the magnetic Ward three-point coefficient
force the four-point calibration in the unit shear. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Fixed Geometry
open scoped Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {P : Four} {K : Kernel 2} {Δ B : ℝ}

namespace Shear

private theorem square_tendsto : Tendsto (fun h : ℝ => h ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h.pow 2
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact pow_pos (show 0 < h from hh) _

private theorem normalization (Δ : ℝ) :
    2 ^ (2 * Δ - 3) / 2 * (∑ t : Bool, (direction t : ℝ) * ∑ _ : Fin 2,
      -(3 * Δ) / (8 * Real.pi) * 2 ^ (3 - 2 * Δ) * ((direction t : ℝ) / 2)) =
      -(3 * Δ) / (8 * Real.pi) := by
  have hp : (2 : ℝ) ^ (2 * Δ - 3) * 2 ^ (3 - 2 * Δ) = 1 := by
    rw [← Real.rpow_add (by norm_num), show 2 * Δ - 3 + (3 - 2 * Δ) = 0 by ring, Real.rpow_zero]
  simp [direction]
  linear_combination -(3 * Δ) / (8 * Real.pi) * hp

theorem weighted_square_limit (hK : ConformalFour P Δ)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hs : HasPointSplitting G Δ B) (ht : HasStressThreePoint G Δ) :
    Tendsto (fun h => -(3 * Δ) / (8 * Real.pi * B) * shearSquare P Δ h)
      (𝓝[>] 0) (𝓝 (-(3 * Δ) / (8 * Real.pi))) := by
  have hw := (tendsto_finsetSum Finset.univ fun t _ =>
    (tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_split hs ht t j).comp square_tendsto).const_mul (direction t : ℝ)
    ).const_mul (2 ^ (2 * Δ - 3) / 2)
  rw [normalization] at hw
  apply hw.congr'
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with h hh hh'
  exact (square_identity hK hm B hh hh').symm

end Shear

/-- A four-point version only needs inversion and positive similarities
of the scalar kernel, and its identification at distinct configurations. -/
theorem shear_of_four (hΔ : 0 < Δ) (hK : ConformalFour P Δ)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hs : HasPointSplitting G Δ B) (ht : HasStressThreePoint G Δ) :
    Tendsto (shearSquare P Δ) (𝓝[>] 0) (𝓝 B) := by
  have hB := nonzero_of_splitting hΔ hs ht
  have hn : -(3 * Δ) / (8 * Real.pi * B) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (mul_ne_zero (by positivity) hB)
  have hw := (Shear.weighted_square_limit hK hm hs ht).div_const (-(3 * Δ) / (8 * Real.pi * B))
  rw [show -(3 * Δ) / (8 * Real.pi) / (-(3 * Δ) / (8 * Real.pi * B)) = B by field_simp] at hw
  exact hw.congr' (Eventually.of_forall fun h => mul_div_cancel_left₀ _ hn)

/-- The radial measurement is fixed by the very same fourth moment
as the one in the conformal magnetic scaling limit. -/
theorem shear_of_splitting (hΔ : 0 < Δ) (hK : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hs : HasPointSplitting G Δ B) (ht : HasStressThreePoint G Δ) :
    Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B) := by
  apply shear_of_four hΔ _ (hm 4) hs ht
  intro l x hx
  refine ⟨?_, (hK 4 l x hx).2⟩
  simpa only [Nat.cast_ofNat] using (hK 4 l x hx).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
