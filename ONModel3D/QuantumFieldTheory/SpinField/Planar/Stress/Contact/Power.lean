module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Layer

/-! Uniform constants for finite sums of dyadic estimates. All summands
share the same stopping layer after increasing its fixed multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {ι : Type} [Fintype ι] {D : Calibration} {a : ℕ → Spacing} {ξ : ℝ}

def PowerBound (a : ℕ → Spacing) (D : Calibration) (ξ : ℝ)
    (G : ℕ → ℕ → Bool → Width → ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ j bottom w,
    AtLayer (stopRadius L (a k) D k (fun _ => w)) j bottom →
      |G k j bottom w| ≤ C * shellSize j ^ ξ

theorem PowerBound.sum {G : ι → ℕ → ℕ → Bool → Width → ℝ}
    (h : ∀ i, PowerBound a D ξ (G i)) :
    PowerBound a D ξ (fun k j bottom w => ∑ i, G i k j bottom w) := by
  unfold PowerBound at *
  filter_upwards [eventually_all.mpr h] with L hL
  choose C hC hc using hL
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  filter_upwards [eventually_all.mpr hc] with k hk j bottom w hj
  rw [Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hk i j bottom w hj)

theorem PowerBound.uniform {G : ι → ℕ → ℕ → Bool → Width → ℝ}
    (h : ∀ i, PowerBound a D ξ (G i)) :
    ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ j bottom w,
      AtLayer (stopRadius L (a k) D k (fun _ => w)) j bottom →
      ∀ i, |G i k j bottom w| ≤ C * shellSize j ^ ξ := by
  unfold PowerBound at h
  filter_upwards [eventually_all.mpr h] with L hL
  choose C hC hc using hL
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), ?_⟩
  filter_upwards [eventually_all.mpr hc] with k hk j bottom w hj i
  have hp := Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ i)
  exact (hk i j bottom w hj).trans (mul_le_mul_of_nonneg_right hp
    (Real.rpow_nonneg (shellSize_pos j).le _))

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
