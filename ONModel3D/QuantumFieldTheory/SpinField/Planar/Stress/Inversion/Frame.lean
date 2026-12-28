module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection

/-! The fixed time reflection preserves the six unoriented diagonals.
Thus the reflected pairing is symmetric even before the full rotation
law is known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Conservation (frame frame_diagonal frame_twice frame_orthogonal Permutes Word)
open Splitting (symmetricPart symmetricPart_symm head_symmetric_of_polarized)

variable {n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n}
    {x u : Point 2} {h Δ B : ℝ} {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2}

def Frames (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2 ⊕ Tensor) : Prop :=
  ∀ y : Config 2 n, Function.Injective y →
    G n (transform frame ∘ l) (frame.mulVec ∘ y) = G n l y

theorem frame_injective : Function.Injective frame.mulVec :=
  (show Function.Involutive frame.mulVec from frame_twice).injective

private def mirrorSign (k : Fin 3) (s : Bool) : Bool := if k = 0 then s else !s

private theorem mirror_direction (k : Fin 3) (s : Bool) :
    frame.mulVec (faceDirection k (mirrorSign k s)) =
      if k = 0 then faceDirection k s else -faceDirection k s := by
  rw [frame_diagonal]
  funext i
  fin_cases k <;> cases s <;> fin_cases i <;>
    norm_num [Matrix.mulVec_diagonal, faceDirection, axes, mirrorSign, axis,
      Pi.single_apply, direction]

private theorem mirror_weight (A : Tensor) (k : Fin 3) (s : Bool) :
    weight (frame * A * frame.transpose) k s = weight A k (mirrorSign k s) := by
  rw [frame_diagonal, diagonal_transpose]
  fin_cases k <;> cases s <;>
    norm_num [weight, axes, direction, mirrorSign, diagonal_mul, mul_diagonal, trace_fin_three]

theorem pair_neg (he : Permutes G) (l : Fin n → Fin 2 ⊕ Tensor)
    (hd : Function.Injective (Fin.cons (x + h • u) (Fin.cons (x - h • u) y))) (Δ : ℝ) :
    pair G Δ l y x (-u) h = pair G Δ l y x u h := by
  simp only [pair, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw := he _ (Fin.cons (.inl i) (Fin.cons (.inl i) l)) _ hd (Equiv.swap 0 1)
  exact (congrArg₂ (G (n + 2)) (Matrix.cons_cons_comp_swap_zero_one (.inl i) (.inl i) l)
    (Matrix.cons_cons_comp_swap_zero_one (x + h • u) (x - h • u) y)).symm.trans hw

theorem frame_pair
    (ih : ∀ i : Fin 2, Frames G (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hd : Function.Injective (Fin.cons (x + h • u) (Fin.cons (x - h • u) y))) (Δ : ℝ) :
    pair G Δ (transform frame ∘ l) (frame.mulVec ∘ y) (frame.mulVec x) (frame.mulVec u) h =
      pair G Δ l y x u h := by
  unfold pair
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw := ih i _ hd
  rw [Fin.comp_cons, Fin.comp_cons, Fin.comp_cons, Fin.comp_cons, mulVec_add, mulVec_sub,
    mulVec_smul] at hw
  exact hw

theorem frame_split (he : Permutes G)
    (ih : ∀ i : Fin 2, Frames G (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hx : Function.Injective (Fin.cons x y)) (A : Tensor) (Δ B : ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      splitStress G Δ B h (frame * A * frame.transpose) (frame.mulVec x) (transform frame ∘ l)
        (frame.mulVec ∘ y) = splitStress G Δ B h A x l y := by
  have hx' : Function.Injective (Fin.cons (frame.mulVec x) (frame.mulVec ∘ y)) := by
    rw [← Fin.comp_cons]
    exact frame_injective.comp hx
  filter_upwards [self_mem_nhdsWithin, Splitting.eventually_injective hx,
    Splitting.eventually_injective hx'] with h hh hd hd'
  change 0 < h at hh
  rw [splitStress_eq G Δ B hh, splitStress_eq G Δ B hh]
  simp only [read, Matrix.one_mulVec, sample]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  have hm : Function.Involutive (mirrorSign k) := by
    intro s
    by_cases hk : k = 0 <;> simp [mirrorSign, hk]
  refine Fintype.sum_equiv hm.toPerm _ _ fun s => ?_
  change _ = weight A k (mirrorSign k s) * _
  rw [mirror_weight]
  congr 1
  have hpair := frame_pair ih (hd k (mirrorSign k s)) Δ
  rw [mirror_direction] at hpair
  by_cases hk : k = 0
  · rwa [ite_eq_left hk] at hpair
  · rw [ite_eq_right hk, pair_neg he _ (hd' k s)] at hpair
    exact hpair

theorem all_frames (hk : Conformal K Δ)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (he : Permutes G) (hg : IsPolarized G) (hs : HasPointSplitting G Δ B) :
    ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Frames G l := by
  apply Splitting.induction (fun _ l => Frames G l)
  · intro n c x hx
    change G n (.inl ∘ c) (frame.mulVec ∘ x) = _
    rw [hm _ _ _ (frame_injective.comp hx), hm _ _ _ hx]
    simpa only [Function.comp_def, one_smul, add_zero, Real.one_rpow, one_mul] using
      (hk n c x hx).1 frame 0 1 frame_orthogonal one_pos
  · intro n l π ih x hx
    rw [← he n l x hx π, ← he _ _ _ (frame_injective.comp hx) π]
    exact ih _ (hx.comp π.injective)
  · intro n l A ih z hz
    rw [← Fin.cons_self_tail z] at hz ⊢
    rw [Fin.comp_cons, Fin.comp_cons]
    let x := z 0
    let y := Fin.tail z
    have hx : Function.Injective (Fin.cons (frame.mulVec x) (frame.mulVec ∘ y)) := by
      rw [← Fin.comp_cons]
      exact frame_injective.comp hz
    change G _ (Fin.cons (.inr (frame * A * frame.transpose)) (transform frame ∘ l)) _ = _
    rw [← head_symmetric_of_polarized hg hx, symmetric_transform, ← head_symmetric_of_polarized hg hz]
    exact tendsto_nhds_unique
      ((hs _ _ _ _ hx _ (conjugate_symm frame (symmetricPart_symm A))).congr'
        (frame_split he ih hz (symmetricPart A) Δ B)) (hs _ _ _ _ hz _ (symmetricPart_symm A))

theorem pairing_symm_of_frames (he : Permutes G)
    (hf : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Frames G l) (a b : Word) :
    reflectedPairing G a b = reflectedPairing G b a :=
  Conservation.pairing_comm_of_frame he hf a b

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
