module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Flux.Combine

/-! # Reduction of the local law to basis polarizations

It suffices to test the two spin components, the three coordinate
directions of the current and the symmetric tensors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open QFTInfra.CFT QFTInfra.Foundation

variable {G : Mixed} {P : Current.Mixed} {Q : ScalarStressKernel 2 (Fin 2)}
  {Δ Bj Bt : ℝ} {n : ℕ} {l : Fin n → Label} {i : Fin n}

/-- Coordinates of a linear functional. -/
theorem linear_basis {d : ℕ} {F : (Fin d → ℝ) → ℝ} (hF : IsLinearMap ℝ F) (v : Fin d → ℝ) :
    F v = ∑ a, v a * F (Pi.single a 1) := by
  have h := congrArg (IsLinearMap.mk' F hF) (pi_eq_sum_univ' v)
  simp only [map_sum, map_smul, smul_eq_mul] at h
  exact h

theorem localLaw_spin (hG : IsPolarized G)
    (h : ∀ a : Fin 2, LocalLaw G Δ (Function.update l i (spin a))) (s : Current.SpinVector) :
    LocalLaw G Δ (Function.update l i (.inl (.inl s))) := by
  refine localLaw_combine hG l i _ s spin (fun _ => rfl)
    (fun w y hy j => linear_basis (hG.spin _ w y hy j) s) (fun R N w y hy j => ?_) h
  have hz : G N (Function.update w j (.inl (.inl 0))) y = 0 := (hG.spin N w y hy j).map_zero
  change G N (Function.update w j (.inl (.inl 0))) y =
    ∑ k, s k * G N (Function.update w j (.inl (.inl 0))) y
  simp only [hz, mul_zero, Finset.sum_const_zero]

theorem localLaw_axial (hG : IsPolarized G)
    (h : ∀ a : Fin 3, LocalLaw G Δ (Function.update l i (axial (axis a)))) (v : Point 2) :
    LocalLaw G Δ (Function.update l i (axial v)) := by
  refine localLaw_combine hG l i _ v (fun a => axial (axis a)) (fun _ => rfl)
    (fun w y hy j => linear_basis (hG.current _ w y hy j) v) (fun R N w y hy j => ?_) h
  have hR : IsLinearMap ℝ fun u : Point 2 => G N (Function.update w j (axial (R.mulVec u))) y :=
    ⟨fun u t => by rw [Matrix.mulVec_add]; exact (hG.current N w y hy j).map_add _ _,
      fun r u => by rw [Matrix.mulVec_smul]; exact (hG.current N w y hy j).map_smul _ _⟩
  exact linear_basis hR v

/-- Only the symmetric part of a tensor polarization is visible. -/
theorem tensor_symmetrize (hG : IsSplit Δ Bj Bt P Q G) {N : ℕ} (w : Fin N → Label)
    {y : Config 2 N} (hy : Function.Injective y) (j : Fin N) (A : Frame 2) :
    G N (Function.update w j (.inr ((1/2 : ℝ) • (A + A.transpose)))) y =
      G N (Function.update w j (.inr A)) y := by
  have hl := hG.tensorLinear N w y hy j
  have h₁ := hl.map_smul (1/2 : ℝ) (A + A.transpose)
  have h₂ := hl.map_add A A.transpose
  have h₃ := (hG.tensorReduced N w y hy j).1 A
  rw [h₁, h₂, h₃, smul_eq_mul]
  ring

theorem localLaw_tensor (hG : IsSplit Δ Bj Bt P Q G)
    (h : ∀ A : Frame 2, A.IsSymm → LocalLaw G Δ (Function.update l i (.inr A))) (A : Frame 2) :
    LocalLaw G Δ (Function.update l i (.inr A)) := by
  have hs : ((1/2 : ℝ) • (A + A.transpose)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  refine localLaw_combine hG.polarized l i _ (fun _ : Unit => 1)
    (fun _ => .inr ((1/2 : ℝ) • (A + A.transpose))) (fun _ => rfl)
    (fun w y hy j => ?_) (fun R N w y hy j => ?_) fun _ => h _ hs
  · rw [Fintype.sum_unique, one_mul, tensor_symmetrize hG w hy]
  · have he : R * ((1/2 : ℝ) • (A + A.transpose)) +
        ((1/2 : ℝ) • (A + A.transpose)) * R.transpose =
          (1/2 : ℝ) • ((R * A + A * R.transpose) + (R * A + A * R.transpose).transpose) := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, ← smul_add]
      congr 1
      abel
    rw [Fintype.sum_unique, one_mul]
    change G N (Function.update w j (.inr (R * A + A * R.transpose))) y =
      G N (Function.update w j (.inr (R * ((1/2 : ℝ) • (A + A.transpose)) +
        ((1/2 : ℝ) • (A + A.transpose)) * R.transpose))) y
    rw [he, tensor_symmetrize hG w hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
