module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Sample

/-! Splitting the lattice work into a scalar trace, a truncated-ray
endpoint, local circulations and the boundary of the sampling box.
The trace couples only to the divergence of the test field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Difference

open Critical QFTInfra.Foundation
open Source (sampled divergence_shear divergence_axial)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable (B : Finset Site) (F : Fin 3 → Site → ℝ) (j : Fin 3) (R : ℕ)

def boundary (i : Fin 3) (x : Site) : ℝ :=
  delta i (fun y => if y ∈ B then 0 else primitive F j R y) x

def loss (i : Fin 3) (x : Site) : ℝ :=
  F i (endPoint j R x) + error F j R i x + boundary B F j R i x

def scalar (x : Site) : ℝ := -3 * primitive F j R x

theorem split (i : Fin 3) (x : Site) :
    F i x = delta i (restrict B (primitive F j R)) x + loss B F j R i x := by
  have he : delta i (restrict B (primitive F j R)) x + boundary B F j R i x =
      delta i (primitive F j R) x := by
    unfold boundary delta restrict
    by_cases h : x + step i ∈ B <;> by_cases h' : x - step i ∈ B <;>
      simp [h, h'] <;> abel
  rw [gradient] at he
  rw [loss]
  linear_combination -he

theorem work (v : Fin 3 → Site → ℝ) :
    pair (thicken B) F v =
      pair (thicken B) (loss B F j R) v -
        ∑ x ∈ B, primitive F j R x * divergence v x := by
  have he : F = (fun i => delta i (restrict B (primitive F j R))) + loss B F j R :=
    funext fun i => funext fun x => split B F j R i x
  conv_lhs => rw [he]
  simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hd (i : Fin 3) :
      ∑ x ∈ thicken B, v i x * delta i (restrict B (primitive F j R)) x =
        -∑ x ∈ B, primitive F j R x * delta i (v i) x := by
    simp_rw [mul_comm (v i _)]
    exact adjoint B i _ _
  conv_lhs => lhs; rw [Finset.sum_comm]
  simp only [hd, Finset.sum_neg_distrib, divergence, Finset.mul_sum]
  conv_lhs => lhs; arg 1; rw [Finset.sum_comm]
  abel

theorem shear (a : Spacing) (m : Motion) :
    pair (thicken B) F (sampled a m.shear) =
      pair (thicken B) (loss B F j R) (sampled a m.shear) := by
  rw [work B F j R]
  simp [divergence_shear]

theorem axial (a : Spacing) (m : Motion) :
    pair (thicken B) F (sampled a m.axial) =
      pair (thicken B) (loss B F j R) (sampled a m.axial) +
        2 * a.val * ∑ x ∈ B, m.weight (latticePoint a.val x) * scalar F j R x := by
  rw [work B F j R, sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => by
    rw [divergence_axial, scalar]
    ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Difference
end
