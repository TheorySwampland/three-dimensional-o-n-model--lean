module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Pair.Kernel

/-! Short-distance row sums and long-distance pointwise estimates for the covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Terminal
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)

variable {N : ℕ+} {β η C : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R d : ℕ} {p : ℤ} {S : Finset Site} {x y : Site} {L : Site → Site → ℝ}

/-- The properties of a kernel used for estimating its projection on cells.
These are uniform on all subsets of a translated box. -/
structure Pairing (S : Finset Site) (R : ℕ) (η C : ℝ) (L : Site → Site → ℝ) : Prop where
  radius_pos : 1 ≤ R
  exponent : 0 < η
  constant : 0 < C
  nonneg : ∀ x y, 0 ≤ L x y
  symm : ∀ x y, L x y = L y x
  diameter : ∀ x ∈ S, ∀ y ∈ S, radius (y-x) ≤ 4*R
  near : ∀ x ∈ S, ∀ d : ℕ, 1 ≤ d → d ≤ R →
    ∑ y ∈ S with radius (y-x) < d, L x y ≤ C * gain R η d
  point : ∀ x ∈ S, ∀ y ∈ S, ∀ d : ℕ, 1 ≤ d → d ≤ radius (y-x) →
    L x y ≤ C * gain R η d / (d:ℝ)^3

theorem cov_near (h : Setting β ν i j) (hR : 1 ≤ R)
    (hp : ∀ v : ℝ, 1/R ≤ v → v ≤ 1 → ∀ p : ℤ, ∀ x ∈ front₀ p 0 R R,
      ∑ y ∈ front₀ p 0 R R with |(y 0:ℝ) - x 0| ≤ v * R,
        link ν.toMeasure (amp i j x) (amp i j y) ≤ C * unit i j ν R * v^(1-2*η))
    (hS : S ⊆ front₀ p 0 R R) (hx : x ∈ S) (hd : 1 ≤ d) (hd' : d ≤ R) :
    ∑ y ∈ S with radius (y-x) < d, covariance i j ν R x y ≤ C * gain R η d := by
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hf := hp ((d:ℝ)/R) (div_le_div_of_nonneg_right (cast_one hd) hr.le)
    ((div_le_one hr).mpr (Nat.cast_le.mpr hd')) p x (hS hx)
  unfold covariance gain
  rw [← sum_div, div_le_iff₀ (unit_pos h hR), mul_right_comm]
  refine le_trans ?_ hf
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ =>
    Screen.link_signal_nonneg h (S := {x,y}) ⟨x,by simp⟩ ⟨y,by simp⟩)
  intro y hy
  obtain ⟨hy, hh⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨hS hy, ?_⟩
  rw [div_mul_cancel₀ _ hr.ne']
  have hv := Nat.cast_le (α := ℝ) |>.mpr ((Growth.coord_le (y-x) 0).trans hh.le)
  simpa only [Nat.cast_natAbs, Int.cast_abs, Pi.sub_apply, Int.cast_sub] using hv

theorem pairing (h : Setting β ν i j) (hη : 0 < η) (hη' : η ≤ 1/20) (C₀ : ℝ) :
    ∃ C > (0:ℝ), Late i j ν η C₀ fun R => ∀ {p : ℤ} {S : Finset Site},
      S ⊆ front₀ p 0 R R → Pairing S R η C (covariance i j ν R) := by
  obtain ⟨C, hC, R₁, h₁⟩ := layer_box h hη hη' C₀
  obtain ⟨B, hB, R₂, h₂⟩ := charge_box h hη C₀
  refine ⟨max C (B*4^(2+2*η)), lt_max_of_lt_left hC, max R₁ R₂, fun R hR hs p S hS => ?_⟩
  obtain ⟨hr, -, hp⟩ := h₂ R (le_of_max_le_right hR) hs
  refine ⟨hr, hη, lt_max_of_lt_left hC, cov_nonneg h hr, cov_symm _ _ _ _,
    fun x hx y hy => radius_le.mpr (diff_box (hS hx) (hS hy)), ?_, ?_⟩
  · exact fun x hx d hd hd' =>
      (cov_near h hr (h₁ R (le_of_max_le_left hR) hs) hS hx hd hd').trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) gain_nonneg)
  · exact fun x hx y hy d hd hd' => (cov_point h hr hη hB hp (hS hx) (hS hy) hd hd').trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) gain_nonneg)
        (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
