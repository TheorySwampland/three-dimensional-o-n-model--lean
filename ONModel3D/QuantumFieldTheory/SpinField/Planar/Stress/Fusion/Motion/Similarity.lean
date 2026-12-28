module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion.Smooth

/-!
# Finite similarities of the reflected spectator coordinates

Applying a rotation and dilation to the radial word applies the inverse
rotation and the same dilation at the interior point. The polarization
is pulled back by conjugation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Insertion.Radial Stress.Geometry
open scoped Topology ContDiff
open Matrix ScalarStressKernel

variable {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {x : Config 2 n} {u : Point 2}

namespace Motion

variable {Q : Tensor} {t : ℝ}

def frame (t : ℝ) (Q : Tensor) (x : Config 2 n) : Config 2 n :=
  fun j => t • Q.mulVec (x j)

theorem inverse_frame (ht : 0 < t) (hQ : Q.transpose * Q = 1) (x : Config 2 n) :
    (fun v => t⁻¹ • Q.mulVec v + 0) ∘ (inversion ∘ x) = inversion ∘ frame t Q x := by
  funext j
  simp only [Function.comp_apply, frame, add_zero, inv_scale ht]
  rw [inversion, inversion, radius_mulVec hQ, mulVec_smul]

theorem frame_cons (ht : 0 < t) (hQ : Q.transpose * Q = 1)
    (u : Point 2) (x : Config 2 n) :
    (fun v => t⁻¹ • Q.mulVec v + 0) ∘
      Fin.cons (t • Q.transpose.mulVec u) (inversion ∘ x) =
      Fin.cons u (inversion ∘ frame t Q x) := by
  have hQ' : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
  rw [Fin.comp_cons, inverse_frame ht hQ]
  simp only [mulVec_smul, inv_smul_smul₀ ht.ne', add_zero, mulVec_mulVec, hQ',
    one_mulVec]

theorem frame_two (ht : 0 < t) (hQ : Q.transpose * Q = 1)
    (u : Point 2) (x : Config 2 n) :
    (fun v => t⁻¹ • Q.mulVec v + 0) ∘
      Fin.cons (t • Q.transpose.mulVec u) (Fin.cons 0 (inversion ∘ x)) =
      Fin.cons u (Fin.cons 0 (inversion ∘ frame t Q x)) := by
  have hQ' : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
  rw [Fin.comp_cons, Fin.comp_cons, inverse_frame ht hQ]
  simp only [mulVec_smul, inv_smul_smul₀ ht.ne', add_zero, mulVec_mulVec, hQ',
    one_mulVec, mulVec_zero, smul_zero]

theorem factor_frame (ht : 0 < t) (hQ : Q.transpose * Q = 1) (Δ : ℝ) (x : Config 2 n) :
    radialFactor Δ (frame t Q x) = t ^ (-(2 * ((n : ℝ) * Δ))) * radialFactor Δ x := by
  have hrot : size Δ (fun j => Q.mulVec (x j)) = size Δ x := by
    simp only [size, radius_mulVec hQ]
  change (size Δ (t • (fun j => Q.mulVec (x j))))⁻¹ = _ * (size Δ x)⁻¹
  rw [size_scale Δ ht, hrot, energy_eq Δ n ht, mul_inv, Real.rpow_neg ht.le,
    two_mul, Real.rpow_add ht, sq]

theorem scale_cancel (ht : 0 < t) (d e a b : ℝ) :
    t ^ (-(2 * e)) * a * ((t⁻¹) ^ (-(d + e)) * b) = t ^ (d - e) * (a * b) := by
  rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg,
    mul_assoc, ← mul_assoc a, mul_comm a (t ^ (d + e)), mul_assoc _ a, ← mul_assoc,
    ← Real.rpow_add ht, show -(2 * e) + (d + e) = d - e by ring]

theorem magnet_frame (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (ht : 0 < t) (hQ : Q.transpose * Q = 1) (hr : t * radius u < 1)
    (i : Fin 2) (l : Fin n → Fin 2) :
    magnet G Δ i l u (frame t Q x) =
      t ^ (Δ - n * Δ) * magnet G Δ i l (t • Q.transpose.mulVec u) x := by
  have hQ' : Q.transpose.transpose * Q.transpose = 1 := by
    rw [transpose_transpose, mul_eq_one_comm]
    exact hQ
  have hru : radius (t • Q.transpose.mulVec u) < 1 := by
    rw [radius_smul ht.le, radius_mulVec hQ']
    exact hr
  let L : Fin (n + 1) → Fin 2 ⊕ Tensor := Fin.cons (.inl i) (.inl ∘ l)
  have he := (hg.primary _ L _ (magnet_distinct hx hru)).1 Q 0 _ hQ (inv_pos.mpr ht)
  have hl : transform Q ∘ L = L := by
    unfold L
    rw [Fin.comp_cons]
    rfl
  have hd : (∑ j, dimension (fun _ => Δ) (L j)) = Δ + n * Δ := by
    simp [L, Fin.sum_univ_succ, dimension]
  rw [hl, hd] at he
  unfold magnet
  rw [← frame_cons ht hQ, factor_frame ht hQ, ← scale_cancel ht]
  exact congrArg (_ * ·) he

theorem correlator_frame (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (ht : 0 < t) (hQ : Q.transpose * Q = 1) (hu : u ≠ 0) (hr : t * radius u < 1)
    (i : Fin 2) (l : Fin n → Fin 2) (A : Tensor) :
    correlator G Δ i l A u (frame t Q x) =
      t ^ (3 + Δ - n * Δ) * correlator G Δ i l (Q.transpose * A * Q)
        (t • Q.transpose.mulVec u) x := by
  have hQ' : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQ
  have hru : radius (t • Q.transpose.mulVec u) < 1 := by
    rw [radius_smul ht.le, radius_mulVec (by rw [transpose_transpose, hQ'])]
    exact hr
  have hu' : t • Q.transpose.mulVec u ≠ 0 := by
    refine smul_ne_zero ht.ne' fun he => hu ?_
    rw [← one_mulVec u, ← hQ', ← mulVec_mulVec, he, mulVec_zero]
  let L : Fin (n + 1) → Fin 2 ⊕ Tensor := Fin.cons (.inl i) (.inl ∘ l)
  let R (D : Tensor) : Fin (n + 2) → Fin 2 ⊕ Tensor := Fin.cons (.inr D) L
  have he := (hg.primary _ (R (Q.transpose * A * Q)) _
    (correlator_distinct hx hu' hru)).1 Q 0 _ hQ (inv_pos.mpr ht)
  have hl : transform Q ∘ R (Q.transpose * A * Q) = R A := by
    unfold R L
    rw [Fin.comp_cons, Fin.comp_cons]
    simp only [transform, ← Matrix.mul_assoc, hQ', one_mul, Matrix.mul_assoc A Q Q.transpose,
      mul_one]
    rfl
  have hd : (∑ j, dimension (fun _ => Δ) (R (Q.transpose * A * Q) j)) =
      (3 + Δ) + n * Δ := by
    simp [R, L, Fin.sum_univ_succ, dimension]
    ring
  rw [hl, hd] at he
  unfold correlator
  rw [← frame_two ht hQ, factor_frame ht hQ, ← scale_cancel ht]
  exact congrArg (_ * ·) he

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux
end
