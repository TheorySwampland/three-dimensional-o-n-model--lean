module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Cluster

/-! The two probes are normalized on the center legs. Signed permutations force zero off-diagonal readings and equal diagonal readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Critical (Spacing)
open Letter.Period.Magnetic
open Short (lens lens_val)
open Slot (shrinkBy)
open Letter.Period.Magnetic.Germ (WeakBound)

variable {J : Type} [CommRing J] [Algebra ℝ J] {L : Space J →ₗ[J] J}
    {γ : ℝ} {h : J} {B : Spacing}

variable {P : Fin 2 → Space J →ₗ[J] J} {x : Fin 2 → Space J} {d : J}

/-- The three scalar identities used from the color symmetry, together
with the geometry of the two endpoints. -/
structure Color (L : Space J →ₗ[J] J) (B : Spacing) (P : Fin 2 → Space J →ₗ[J] J)
    (x : Fin 2 → Space J) (d : J) : Prop where
  localWord : ∀ i, Polar L B (x i)
  exterior : ∀ i, P i ∈ outside L
  normalize : ∀ i j, d * P i (phi J j) = if i = j then 1 else 0
  off : ∀ i j, i ≠ j → ∀ n : ℕ, P i ((radial J B^n) (x j)) = 0
  equal : ∀ i j, ∀ n : ℕ, P i ((radial J B^n) (x i)) = P j ((radial J B^n) (x j))

namespace Color

omit [Algebra ℝ J] in
theorem coordinate (a : Color L B P x d) (c : Fin 2 → J) (i : Fin 2) :
    d * P i (magnet J c) = c i := by
  rw [magnet_apply,map_sum,Finset.mul_sum]
  simp only [map_smul,smul_eq_mul]
  have he (j) : d * (c j * P i (phi J j)) = c j * (if i = j then 1 else 0) := by
    rw [mul_left_comm,a.normalize]
  simp only [he,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

omit [Algebra ℝ J] in
theorem reconstruct (a : Color L B P x d) {c : Fin 2 → J} {i : Fin 2}
    (he : ∀ j, j ≠ i → P j (magnet J c) = 0) :
    magnet J c = (d * P i (magnet J c)) • phi J i := by
  have hz (j : Fin 2) (hj : j ≠ i) : c j = 0 := by
    rw [← a.coordinate c j,he j hj,mul_zero]
  rw [a.coordinate,magnet_apply]
  exact Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj,zero_smul]) (fun h =>
    (h (Finset.mem_univ i)).elim)

end Color

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
