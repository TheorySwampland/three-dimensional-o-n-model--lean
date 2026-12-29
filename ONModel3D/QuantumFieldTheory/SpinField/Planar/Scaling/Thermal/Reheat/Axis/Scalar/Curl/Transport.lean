module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Tilt.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Exterior

/-! Local orthogonal covariance and magnetic sign invariance of
a trace-free tensor pass to its contracted derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open Filter QFTInfra.Foundation
open Stress.Insertion.Radial (Word exterior_ne)
open Stress.Insertion.Radial.Mirror (Balanced)
open scoped Topology

structure TensorLaw (F : Entries) : Prop where
  turns : ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) → ∀ B : Stress.Tensor, B.transpose * B = 1 → ∀ i j,
    F n l (B.mulVec ∘ y) i j (B.mulVec x) =
      ∑ a, ∑ b, B i a * B j b * F n l y a b x
  signs : ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) → ∀ (k : Fin 2) i j,
    (∏ a, if l a = k then (-1:ℝ) else 1) * F n l y i j x = F n l y i j x
  trace : ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) → ∑ i, F n l y i i x = 0

private theorem separated_eventually {n : ℕ} {y : Config 2 n} {x : Point 2}
    (hi : Function.Injective (Fin.cons x y)) :
    ∀ᶠ z in 𝓝 x, Function.Injective (Fin.cons z y) := by
  obtain ⟨hx,hy⟩ := Fin.cons_injective_iff.mp hi
  have hn (k : Fin n) : x ≠ y k := fun he => hx ⟨k,he.symm⟩
  have he (k : Fin n) : ∀ᶠ z in 𝓝 x, z ≠ y k :=
    continuous_id.continuousAt.eventually_ne (hn k)
  exact (eventually_all.mpr he).mono fun z hz =>
    Fin.cons_injective_iff.mpr ⟨fun ⟨k,hk⟩ => hz k hk.symm,hy⟩

private theorem centered_outer (a : Word) : Function.Injective (Fin.cons 0 a.outer) :=
  Fin.cons_injective_iff.mpr ⟨fun ⟨k,hk⟩ => exterior_ne a.outside k hk,a.outer_distinct⟩

variable {F : Entries} {n : ℕ} {y : Config 2 n} {x : Point 2}

theorem TensorLaw.parity (h : TensorLaw F) (l : Fin n → Fin 2)
    (hi : Function.Injective (Fin.cons x y)) (hl : ¬Balanced l) (i j : Fin 3) :
    F n l y i j x = 0 := by
  classical
  unfold Stress.Insertion.Radial.Mirror.Balanced at hl
  obtain ⟨k,hk⟩ := not_forall.mp hl
  have hzero : ((∏ a, if l a = k then (-1:ℝ) else 1) - 1) * F n l y i j x = 0 := by
    rw [sub_mul, one_mul, h.signs l y x hi k i j, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hk)

theorem TensorLaw.contraction_turns (h : TensorLaw F) (l : Fin n → Fin 2)
    (hi : Function.Injective (Fin.cons x y))
    (hd : ∀ i j, DifferentiableAt ℝ (F n l y i j) x)
    (B : Stress.Tensor) (hB : B.transpose * B = 1) :
    contraction (F n l (B.mulVec ∘ y)) (B.mulVec x) = B.mulVec (contraction (F n l y) x) := by
  have hleft : B.transpose.mulVec (B.mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
  have hcont : Continuous B.transpose.mulVec :=
    B.transpose.mulVecLin.toContinuousLinearMap.continuous
  have ht : Tendsto B.transpose.mulVec (𝓝 (B.mulVec x)) (𝓝 x) := by
    simpa only [hleft] using hcont.continuousAt.tendsto (x := B.mulVec x)
  refine contraction_transport hB hd fun i j => ?_
  filter_upwards [ht.eventually (separated_eventually hi)] with z hz
  have he := h.turns l y (B.transpose.mulVec z) hz B hB i j
  have hright : B.mulVec (B.transpose.mulVec z) = z := by
    rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp hB, Matrix.one_mulVec]
  have ha : B.transpose.mulVec (z-B.mulVec x)+x = B.transpose.mulVec z := by
    rw [Matrix.mulVec_sub, hleft, sub_add_cancel]
  rw [ha]
  simpa only [hright] using he

theorem TensorLaw.contraction_parity (h : TensorLaw F) (l : Fin n → Fin 2)
    (hi : Function.Injective (Fin.cons x y)) (hl : ¬Balanced l) :
    contraction (F n l y) x = 0 := by
  have hz (i j : Fin 3) : F n l y i j =ᶠ[𝓝 x] fun _ => 0 :=
    (separated_eventually hi).mono fun _ hu => h.parity l hu hl i j
  funext j
  apply Finset.sum_eq_zero
  intro i _
  rw [(hz i j).fderiv_eq]
  simp

theorem TensorLaw.contraction_word (h : TensorLaw F)
    (hd : ∀ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
      Function.Injective (Fin.cons x y) → ∀ i j, DifferentiableAt ℝ (F n l y i j) x)
    (a : Word) (B : Stress.Tensor) (hB : B.transpose * B = 1) (i : Fin 3) :
    contraction (F a.length a.label (B.mulVec ∘ a.outer)) 0 i =
      ∑ j, B i j * contraction (F a.length a.label a.outer) 0 j := by
  have hi := centered_outer a
  have he := h.contraction_turns a.label hi (hd a.label a.outer 0 hi) B hB
  rw [Matrix.mulVec_zero] at he
  simpa only [Matrix.mulVec_apply_eq_sum] using congrFun he i

theorem TensorLaw.contraction_unbalanced (h : TensorLaw F) (a : Word) (ha : ¬Balanced a.label) :
    contraction (F a.length a.label a.outer) 0 = 0 :=
  h.contraction_parity a.label (centered_outer a) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
end
