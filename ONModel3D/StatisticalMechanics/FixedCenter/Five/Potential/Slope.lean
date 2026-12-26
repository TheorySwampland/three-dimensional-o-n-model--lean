module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Envelope
import Mathlib.Tactic.Linarith

/-! Reading the slopes of the envelope from the upper barriers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential

open Filter Topology

private theorem slope_le {a b C : ℝ} (h : ∀ t : ℝ, 0 < t → a * t ≤ b * t + C * t ^ 2) :
    a ≤ b := by
  have hl : Tendsto (fun t : ℝ => b + C * t) (𝓝[>] 0) (𝓝 b) := by
    simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul C).const_add b
      |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  refine le_of_mul_le_mul_right ?_ ht
  linarith only [h t ht]

variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)
variable {K : Set (ι → ℝ)} {U : (ι → ℝ) → (ι → ℝ) → ℝ} {A B : ℝ}
  {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (ι → ℝ)}

/-- At a point of contact, the maximizing slope is the slope of the upper barrier. -/
theorem Envelope.contact (h : Envelope K U A f g) {x y p : E} (hy : y ∈ K) (he : f x = U y x)
    (hU : ∀ v, U y (x + v) ≤ U y x + dotProduct p v + B / 2 * dotProduct v v) :
    g x = p := by
  classical
  have h1 (v : E) :
      dotProduct (g x) v ≤ dotProduct p v + ((A + B) / 2) * dotProduct v v := by
    have h2 := (h.below x y hy v).trans (hU v)
    dsimp only at h2
    linarith only [h2, he]
  ext i
  apply le_antisymm
  · refine slope_le (C := (A + B) / 2) fun t _ => ?_
    simpa only [dotProduct_single, Pi.single_eq_same, sq] using h1 (Pi.single i t)
  · refine slope_le (C := (A + B) / 2) fun t _ => ?_
    have h2 := h1 (Pi.single i (-t))
    simp only [dotProduct_single, Pi.single_eq_same] at h2
    linarith only [h2]

/-- Common coordinate slope bounds are inherited by the envelope. -/
theorem Envelope.coordinate (h : Envelope K U A f g) {H : ℝ}
    (hU : ∀ y ∈ K, ∀ z v, U y (z + v) ≤ U y z + H * ∑ i, |v i|) (x : E) (i : ι) :
    |g x i| ≤ H := by
  classical
  have h1 (t : ℝ) : g x i * t ≤ H * |t| + A / 2 * t ^ 2 := by
    have h2 := (h.lower x (Pi.single i t)).trans
      (h.shift (v := Pi.single i t) (fun y hy z => hU y hy z _) x)
    simp only [dotProduct_single, Pi.single_eq_same] at h2
    have h3 : ∑ j, |(Pi.single i t : E) j| = |t| := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · simp
    rw [h3] at h2
    linarith only [h2]
  rw [abs_le, neg_le]
  constructor
  · refine slope_le (C := A / 2) fun t ht => ?_
    have h2 := h1 (-t)
    rw [abs_neg, abs_of_pos ht] at h2
    linarith only [h2]
  · exact slope_le (C := A / 2) fun t ht => by simpa [abs_of_pos ht] using h1 t

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential
end
