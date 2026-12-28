module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Positive

/-! Linear expansion of a tensor label inside a Hilbert-valued mixed word.
This permits the change of orthogonal frame in the radial chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux.Plane

open QFTInfra.CFT ScalarStressKernel
open Conservation (Word)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {x : Config 2 2}

private theorem pair_update (w : Word) (i : Fin 2) (A : Tensor) :
    Function.update
      (Fin.append (transform Conservation.frame ∘ w.label)
        ![Sum.inr (0 : Tensor), .inl i]) (Fin.natAdd w.length 0) (.inr A) =
    Fin.append (transform Conservation.frame ∘ w.label) ![.inr A, .inl i] := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    have h : Fin.castAdd 2 j ≠ Fin.natAdd w.length 0 := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
      omega
    rw [Function.update_of_ne h, Fin.append_left, Fin.append_left]
  | right j =>
    by_cases hj : j = 0
    · subst j
      simp
    have hv : Fin.natAdd w.length j ≠ Fin.natAdd w.length 0 := by simpa using hj
    rw [Function.update_of_ne hv, Fin.append_right, Fin.append_right]
    fin_cases j
    · exact (hj rfl).elim
    rfl

theorem ket_linear (hg : G.IsConformal (fun _ => Δ))
    (hx : Positive x) (i : Fin 2) (w : Word) :
    IsLinearMap ℝ (fun A : Tensor => ⟪ket G Δ (hx.word ![.inr A, .inl i]), ket G Δ w⟫_ℝ) := by
  let L := Fin.append (transform Conservation.frame ∘ w.label)
    ![Sum.inr (0 : Tensor), .inl i]
  let X := Fin.append (fun a => Conservation.frame.mulVec (w.point a)) x
  have hd : Function.Injective X :=
    Conservation.distinct_pair w (hx.word ![.inr 0, .inl i])
  have h := (hg.stress _ L X hd (Fin.natAdd w.length 0)).1
  simp only [L, Function.update_eq_self, pair_update] at h
  have he (A : Tensor) : ⟪ket G Δ (hx.word ![.inr A, .inl i]), ket G Δ w⟫_ℝ =
      reflectedPairing G w (hx.word ![.inr A, .inl i]) := by
    rw [real_inner_comm, inner_ket hg]
  simp only [he]
  exact h

theorem pair_expansion (hg : G.IsConformal (fun _ => Δ))
    (hx : Positive x) (i : Fin 2) (A : Tensor) :
    positiveState G Δ ![.inr A, .inl i] x =
      ∑ a, ∑ b, A a b • positiveState G Δ ![.inr (Matrix.single a b 1), .inl i] x := by
  let F := fun D : Tensor => ket G Δ (hx.word ![.inr D, .inl i])
  let v := F A - ∑ a, ∑ b, A a b • F (Matrix.single a b 1)
  have hv (w : Word) : ⟪v, ket G Δ w⟫_ℝ = 0 := by
    let L : Tensor →ₗ[ℝ] ℝ := IsLinearMap.mk' _ (ket_linear hg hx i w)
    have he (a b : Fin 3) : Matrix.single a b (A a b) =
        A a b • (Matrix.single a b 1 : Tensor) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    have ha := congrArg L (Matrix.matrix_eq_sum_single A)
    simp only [he, map_sum, map_smul, smul_eq_mul] at ha
    dsimp only [v]
    rw [inner_sub_left, sub_eq_zero]
    simp only [sum_inner, real_inner_smul_left]
    exact ha
  have hz : ⟪v, v⟫_ℝ = 0 := by
    change ⟪v, F A - ∑ a, ∑ b, A a b • F (Matrix.single a b 1)⟫_ℝ = _
    simp only [F, inner_sub_right, inner_sum, real_inner_smul_right, hv,
      mul_zero, Finset.sum_const_zero, sub_zero]
  simp only [positiveState_eq _ _ _ hx]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end WardFlux.Plane

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
