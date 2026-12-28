module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cell.Matrix

/-! Defect of projection on the actual cell matrix. The error splits
into a perturbation, the deviation from a constant on each sensor cell,
and the deficit of the smooth plateau. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Critical StatisticalMechanics NonGaussian

namespace Pulse.Cell


open Matrix Block

section Geometry

variable {I : Type} {N : Nets} {r L : ℕ} {ω : Nets.Sample}
    {b : Bool} {j : I → Nets.Label} {A : Finset I} {c v : Site}

theorem ball_of_nearest (hp : Panel N r ω b j A c L v)
    {i : I} (hi : i ∈ A) {x : Site}
    (hx : nearestSite N ω (j i).1 x = (j i).2) :
    x ∈ ball c L v 4 := by
  obtain ⟨y,hy,hz⟩ := hp.incident i hi
  have hu := (N.mem_footprint.mp hy).2
  have hv := nearestSite_bound N ω (j i).1 x
  rw [hx,Prod.mk.eta] at hv
  have hw := div_le_div_of_nonneg_left (N.length_pos (j i).1).le
    (by norm_num : (0:ℝ) < 2) (by linarith only [N.hk] : 2 ≤ (N.k:ℝ))
  have hd : ‖x-y‖ ≤ width L := by
    rw [← Grid.norm_embed,Grid.embed_sub]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (N.point ω (j i)) _).trans ?_
    rw [norm_sub_rev (N.point ω (j i))]
    linarith only [hv,hu,hw,hp.fits (j i).1]
  rw [ball,mem_move_box] at hz ⊢
  push_cast at hz ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans (by linarith only [hd,hz])

theorem row_mem (hp : Panel N r ω b j A c L v) {B : Finset I} (hs : B ⊆ A)
    (k : Row N r ω j B) : site N r ω j B k ∈ ball c L v 4 :=
  ball_of_nearest hp (hs k.1.property) (mem_sites.mp k.2.property).2

theorem full (hp : Panel N r ω b j A c L v) :
    ∀ i ∈ A, Full N r ω (j i) :=
  fun _ hi _ hx => hp.inside (ball_of_nearest hp hi hx)

end Geometry

private theorem scalar_loss {E : Type} [Fintype E] (f q w : E → ℝ) (c t : ℝ)
    (h : ∑ x, f x ^ 2 ≤ 1)
    (hh : (1 - t) * (Fintype.card E : ℝ) ≤ (∑ x, f x) ^ 2) :
    (∑ x, q x ^ 2) - (∑ x, f x * q x) ^ 2 ≤
      4 * (∑ x, (q x - w x) ^ 2) + 4 * (∑ x, (w x - c) ^ 2) +
      2 * t * ∑ _x : E, c ^ 2 := by
  let y := ∑ x, f x * q x
  let z := (∑ x, f x) * c
  have hs : (y - 2 * z) ^ 2 ≤ ∑ x, (q x - 2 * c) ^ 2 := by
    have he : y - 2 * z = ∑ x, f x * (q x - 2 * c) := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,y,z]
      ring
    rw [he]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun x => q x - 2 * c)).trans
      (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) h)
  have hz : (1 - t) * (∑ _x : E, c ^ 2) ≤ z ^ 2 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
    unfold z
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
  have he : (∑ x, q x ^ 2) + (∑ x, (q x - 2 * c) ^ 2) ≤
      4 * (∑ x, (q x - w x) ^ 2) + 4 * (∑ x, (w x - c) ^ 2) +
      2 * ∑ _x : E, c ^ 2 := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (q x - 2 * w x + c)]
  change _ - y ^ 2 ≤ _
  linarith only [he,hs,hz,sq_nonneg (y-z)]

variable {I : Type} (N : Nets) (r : ℕ) (ω : Nets.Sample) (j : I → Nets.Label) (A : Finset I)

private theorem rowTotal (F : Row N r ω j A × Fin 2 → ℝ) :
    (∑ p, F p) =
      ∑ i : ↥A, ∑ d : Fin 2, ∑ y : ↥(sites N r ω (j i.val)), F (⟨i,y⟩,d) := by
  rw [Fintype.sum_prod_type,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable [Fintype I]

private theorem columnTotal (q : Row N r ω j A × Fin 2 → ℝ) :
    (∑ u, ((matrix N r ω j A)ᵀ *ᵥ q) u ^ 2) =
      ∑ i : ↥A, ∑ d : Fin 2,
        (∑ y : ↥(sites N r ω (j i.val)), phi N ω (j i.val) y.val * q (⟨i,y⟩,d)) ^ 2 := by
  classical
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i ∈ A, ∑ d : Fin 2, ((matrix N r ω j A)ᵀ *ᵥ q) (i,d) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ A) ?_
      intro i _ hi
      simp [transpose_mulVec,hi]
    _ = _ := by
      rw [← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun d _ => by rw [transpose_mulVec,dite_eq_left i.property]

/-- The projection error for general coefficients, compared to an
intermediate array and a constant on each component of each cell. -/
theorem loss_le (hwidth : ∀ i ∈ A, 4 * (N.k : ℝ)^2 ≤ N.length (j i).1)
    (hf : ∀ i ∈ A, Full N r ω (j i))
    (q w : Row N r ω j A × Fin 2 → ℝ) (c : I × Fin 2 → ℝ) :
    let c' := fun p : Row N r ω j A × Fin 2 => c (p.1.1.val,p.2)
    (∑ p, q p ^ 2) - (∑ u, ((matrix N r ω j A)ᵀ *ᵥ q) u ^ 2) ≤
      4 * (∑ p, (q p - w p) ^ 2) + 4 * (∑ p, (w p - c' p) ^ 2) +
      24 / (N.k : ℝ) * ∑ p, c' p ^ 2 := by
  intro c'
  rw [rowTotal N r ω j A (fun p => q p ^ 2),columnTotal N r ω j A q,
    rowTotal N r ω j A (fun p => (q p - w p) ^ 2),
    rowTotal N r ω j A (fun p => (w p - c' p) ^ 2),
    rowTotal N r ω j A (fun p => c' p ^ 2)]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [show 24 / (N.k : ℝ) = 2 * (12 / (N.k : ℝ)) by ring]
  refine scalar_loss (fun x : ↥(sites N r ω (j i.val)) => phi N ω (j i.val) x.val)
    (fun x => q (⟨i,x⟩,d)) (fun x => w (⟨i,x⟩,d)) (c (i.val,d)) (12 / (N.k : ℝ)) ?_ ?_
  · exact (Finset.sum_coe_sort (sites N r ω (j i.val))
      (fun x => phi N ω (j i.val) x ^ 2)).trans_le (sum_sq_le _ _ _ _)
  · rw [Fintype.card_coe,Finset.sum_coe_sort _ (phi N ω (j i.val))]
    exact sq_sum_ge (hwidth _ i.property) (hf _ i.property)

end Pulse.Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
