module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Similarity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Kernel
import Mathlib.Algebra.QuadraticDiscriminant

/-! Vacuum subtraction for a reflected pair of magnetic points. The
right-hand word can carry arbitrary spin and stress labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open MeasureTheory
open Conservation (Word frame frame_time frame_twice frame_orthogonal distinct_pair Permutes)
open Insertion.Radial (append_two)

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {n : ℕ} {x y : Point 2}

/-- The empty moment fixes the vacuum part of the kernel. -/
theorem empty_kernel {μ : FieldLaw 2} (hm : RepresentsCompactMoments μ K) :
    K 0 Fin.elim0 Fin.elim0 = 1 := by
  have ht := (hm 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)).2
  have hconst : K 0 Fin.elim0 = (fun _ => K 0 Fin.elim0 Fin.elim0) :=
    funext fun p => congrArg _ (Subsingleton.elim p Fin.elim0)
  simp only [mixedMoment, Finset.univ_eq_empty, Finset.prod_empty, mul_one, integral_const,
    probReal_univ, one_smul] at ht
  erw [hconst, integral_const] at ht
  have hv : (volume : Measure (Config 2 0)) Set.univ = 1 := by
    rw [volume_pi, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty]
  simpa [Measure.real, hv] using ht.symm

abbrev vacuum : Word where
  length := 0
  point := Fin.elim0
  distinct := Function.injective_of_subsingleton _
  label := Fin.elim0
  positive := fun i => Fin.elim0 i

theorem vacuum_left (G : ScalarStressKernel 2 (Fin 2)) (w : Word) :
    reflectedPairing G vacuum w = G w.length w.label w.point := by
  change G (0 + w.length) (Fin.append (transform frame ∘ vacuum.label) w.label)
    (Fin.append (fun i => frame.mulVec (vacuum.point i)) w.point) = _
  rw [Fin.append_left_nil _ _ rfl, Fin.append_left_nil _ _ rfl]
  exact (show ∀ (n : ℕ) (h : n = w.length),
      G n (w.label ∘ Fin.cast h) (w.point ∘ Fin.cast h) = G w.length w.label w.point from
    fun n h => by subst n; rfl) _ _

theorem vacuum_norm
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hk : K 0 Fin.elim0 Fin.elim0 = 1) :
    reflectedPairing G vacuum vacuum = 1 := by
  rw [vacuum_left]
  have hlabel : vacuum.label = Sum.inl (β := Tensor) ∘ (Fin.elim0 : Fin 0 → Fin 2) :=
    Subsingleton.elim _ _
  rw [hlabel]
  exact (hm _ _ _ vacuum.distinct).trans hk

theorem pairing_symm (he : Permutes G)
    (hS : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Similar G Δ l) (a b : Word) :
    reflectedPairing G a b = reflectedPairing G b a := by
  apply Conservation.pairing_comm_of_frame he _ a b
  intro n l x hx
  simpa only [Function.comp_def, StressTensor.Primary.move, one_smul, add_zero, scaling,
    Real.one_rpow, one_mul] using hS n l x hx frame 0 1 frame_orthogonal one_pos

theorem self_nonneg (hr : G.IsReflectionPositive) (w : Word) :
    0 ≤ reflectedPairing G w w := by
  simpa using hr 1 (fun _ => w) (fun _ => 1)

theorem subtract_sq_le (hr : G.IsReflectionPositive)
    (hs : ∀ a b : Word, reflectedPairing G a b = reflectedPairing G b a)
    (h0 : reflectedPairing G vacuum vacuum = 1) (a w : Word)
    (c : ℝ) (ha : reflectedPairing G a vacuum = c) :
    (reflectedPairing G a w - c * reflectedPairing G vacuum w) ^ 2 ≤
      (reflectedPairing G a a - c ^ 2) * reflectedPairing G w w := by
  have hp (t : ℝ) : 0 ≤
      (reflectedPairing G a a - c ^ 2) * (t * t) +
        2 * (reflectedPairing G a w - c * reflectedPairing G vacuum w) * t +
          reflectedPairing G w w := by
    have h := hr 3 ![a, vacuum, w] ![t, -(t * c), 1]
    simp [Fin.sum_univ_three, hs vacuum a, hs w a, hs w vacuum, ha, h0] at h
    linarith only [h]
  have hd := discrim_le_zero hp
  rw [discrim] at hd
  linarith only [hd]

/-- Positive word whose reflection returns the given negative-time pair. -/
abbrev doublet (i : Fin 2) (hx : x 0 < 0) (hy : y 0 < 0) (hxy : x ≠ y) : Word where
  length := 2
  point := ![frame.mulVec x, frame.mulVec y]
  label := ![.inl i, .inl i]
  distinct := Geometry.injective_two
    ((show Function.Involutive frame.mulVec from frame_twice).injective.ne hxy)
  positive := by
    intro j
    fin_cases j <;> simp [frame_time, hx, hy]

theorem doublet_pair (G : ScalarStressKernel 2 (Fin 2)) (i : Fin 2)
    (hx : x 0 < 0) (hy : y 0 < 0) (hxy : x ≠ y) (w : Word) :
    reflectedPairing G (doublet i hx hy hxy) w =
      G (w.length + 2) (Fin.cons (.inl i) (Fin.cons (.inl i) w.label))
        (Fin.cons x (Fin.cons y w.point)) := by
  have hl : transform frame ∘ (doublet i hx hy hxy).label = ![.inl i, .inl i] := by
    funext j
    change Fin 2 at j
    fin_cases j <;> rfl
  have hp : (fun j => frame.mulVec ((doublet i hx hy hxy).point j)) = ![x, y] := by
    funext j
    change Fin 2 at j
    fin_cases j <;> exact frame_twice _
  change G (2 + w.length) (Fin.append (transform frame ∘ (doublet i hx hy hxy).label) w.label)
    (Fin.append (fun j => frame.mulVec ((doublet i hx hy hxy).point j)) w.point) = _
  erw [hl, hp]
  rw [append_two, append_two]
  generalize (Fin.cons (.inl i) (Fin.cons (.inl i) w.label) : Fin (w.length + 2) → Fin 2 ⊕ Tensor) = l
  generalize (Fin.cons x (Fin.cons y w.point) : Config 2 (w.length + 2)) = z
  exact (show ∀ (m : ℕ) (h : m = w.length + 2),
      G m (l ∘ finCongr h) (z ∘ finCongr h) = G (w.length + 2) l z from
    fun m h => by subst m; rfl) _ _

def power (Δ : ℝ) (x y : Point 2) : ℝ := radius (x - y) ^ (-2 * Δ)

theorem doublet_mean
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hu : UnitTwoPoint K Δ) (i : Fin 2) (hx : x 0 < 0) (hy : y 0 < 0) (hxy : x ≠ y) :
    reflectedPairing G (doublet i hx hy hxy) vacuum = power Δ x y := by
  rw [doublet_pair]
  have he : Fin.cons (.inl i) (Fin.cons (.inl i) vacuum.label) =
      Sum.inl (β := Tensor) ∘ ![i, i] := by
    funext j
    change Fin 2 at j
    fin_cases j <;> rfl
  have hp : Fin.cons x (Fin.cons y vacuum.point) = ![x, y] := by
    funext j
    change Fin 2 at j
    fin_cases j <;> rfl
  rw [he, hp, hm 2 ![i, i] _ (injective_two hxy)]
  have hc := hu i i x y hxy
  simp at hc
  unfold power
  simpa [interaction_radius] using hc

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
