module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Insertion

/-!
# Holomorphic extension along a whole lattice cut

The integer shift is measured in physical units. One direction in
configuration space can move a whole group of insertion points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Metric

variable {n : ℕ}

/-- A bounded holomorphic disk matching every integer shift within it. -/
def CutDisk (a : Spacing) (F : (Fin n → Site) → ℝ) (x D : Fin n → Site) (R M : ℝ) : Prop :=
  ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 R) ∧ (∀ z ∈ ball 0 R, ‖H z‖ ≤ M) ∧
    ∀ j : ℤ, |(j : ℝ) * a.val| < R → H (((j : ℝ) * a.val : ℝ) : ℂ) = (F (x + j • D) : ℂ)

variable {a : Spacing} {F : (Fin n → Site) → ℝ} {x D : Fin n → Site} {R M : ℝ}

theorem CutDisk.mono (h : CutDisk a F x D R M) {r B : ℝ} (hr : r ≤ R) (hB : M ≤ B) :
    CutDisk a F x D r B := by
  obtain ⟨H, hd, hb, he⟩ := h
  exact ⟨H, hd.mono (ball_subset_ball hr),
    fun z hz => (hb z (ball_subset_ball hr hz)).trans hB, fun j hj => he j (hj.trans_le hr)⟩

theorem CutDisk.bound (h : CutDisk a F x D R M) (hR : 0 < R) : |F x| ≤ M := by
  obtain ⟨H, _, hb, he⟩ := h
  have h0 := he 0 (by simpa using hR)
  simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, zero_smul, add_zero] at h0
  simpa only [h0, Complex.norm_real, Real.norm_eq_abs] using hb 0 (mem_ball_self hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end
