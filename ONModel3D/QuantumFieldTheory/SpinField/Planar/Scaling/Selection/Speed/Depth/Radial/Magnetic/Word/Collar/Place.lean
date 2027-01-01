module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Room

/-! Obtain the common spatial translation used by the visibility and projection identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


theorem placed (m : ℕ) (ht : t+1 ≤ B*j)
    (hH : (H:ℝ) ≤ exp (B*(j:ℝ))) (hu : ‖u‖ ≤ exp (B*(j:ℝ))) :
    ∃ N ≥ H, ∃ P : Place (radius B m j) H N (extent m t),
      P.z = width (extent m t) • u := by
  let r := extent m t
  let z := width r • u
  let D := radius B m j
  let M := exp (((B:ℝ)*width m+B)*j)
  have hM : 1 ≤ M := one_le_exp_iff.mpr (by positivity)
  have h₁ : (width r:ℝ) * exp (B*(j:ℝ)) ≤ M :=
    (mul_le_mul_of_nonneg_right (width_le (m := m) ht) (exp_pos _).le).trans_eq
      (by rw [← exp_add,← add_mul])
  have h₂ : (width r:ℝ) ≤ M := (le_mul_of_one_le_right (by positivity)
    (one_le_exp_iff.mpr (by positivity : 0 ≤ B*(j:ℝ)))).trans h₁
  have hz : ‖z‖ ≤ M := (norm_nsmul_le ..).trans
    ((mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans h₁)
  have h₃ : (combine H r:ℝ) ≤ M + M := by
    rw [combine,Nat.cast_add,Nat.cast_mul,mul_comm]
    exact add_le_add ((mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)).trans h₁)
      ((Nat.cast_le.mpr (by unfold width; omega : r ≤ width r)).trans h₂)
  have hD : 8*M ≤ (D:ℝ) := room B m j
  have he : (D:ℝ) ≤ 2*((D/2:ℕ):ℝ)+1 := by exact_mod_cast (show D ≤ 2*(D/2)+1 by omega)
  exact Survey.placed (show ‖z‖ + combine H r ≤ ((D/2:ℕ):ℝ) by linarith only [hM,hz,h₃,hD,he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
