module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Linear.Pull
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Cube.Mirror

/-! Reflecting each sampled occurrence preserves its layer and sign.
For a vertical insertion both legs use the same reflected site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Cloud (tensor power insertAt)
open Replica.Free (Dose mirrorDose mirrorLegs_append)

variable (n : ℕ) (f : Form)

theorem pull_tensor (P N Q R : List Dose) :
    pull n f (tensor P N Q R) = f (tensor (P.map (mirrorDose 0 (middle n)))
      (N.map (mirrorDose 0 (middle n))) (Q.map (mirrorDose 0 (middle n)))
      (R.map (mirrorDose 0 (middle n)))) := by
  simp only [tensor, form_act, Cloud.sum_draw, Cloud.basis, pull_pure, imageTerm,
    Cloud.sample_mirrorDose, mirrorLegs_append, Cloud.mirrorLegs_legs]

theorem pull_power (x : Dose) (i j : ℕ) :
    pull n f (power x i j) = f (power (mirrorDose 0 (middle n) x) i j) := by
  simpa only [power, List.map_replicate, List.map_nil] using
    pull_tensor n f (List.replicate i x) [] (List.replicate j x) []

theorem imageTerm_insert (l : Site) (o : Bool) (t : Cloud.Term) :
    imageTerm n (Cloud.insert l o t) = Cloud.insert (flip n l) o (imageTerm n t) := rfl

theorem pull_insert_tensor (l : Site) (o : Bool) (P N Q R : List Dose) :
    pull n f (insertAt l o (tensor P N Q R)) =
      f (insertAt (flip n l) o (tensor (P.map (mirrorDose 0 (middle n)))
        (N.map (mirrorDose 0 (middle n))) (Q.map (mirrorDose 0 (middle n)))
        (R.map (mirrorDose 0 (middle n))))) := by
  simp only [insertAt, form_act, Cloud.sum_tensor, pull_pure, imageTerm_insert,
    Cloud.sample_mirrorDose]
  simp only [imageTerm, mirrorLegs_append, Cloud.mirrorLegs_legs]

theorem pull_insert_power (l : Site) (o : Bool) (x : Dose) (i j : ℕ) :
    pull n f (insertAt l o (power x i j)) =
      f (insertAt (flip n l) o (power (mirrorDose 0 (middle n) x) i j)) := by
  simpa only [power, List.map_replicate, List.map_nil] using
    pull_insert_tensor n f l o (List.replicate i x) [] (List.replicate j x) []

theorem pull_raise (x v : Dose) (i j : ℕ) :
    pull n f (Cloud.raise v (power x i j)) =
      f (Cloud.raise (mirrorDose 0 (middle n) v) (power (mirrorDose 0 (middle n) x) i j)) := by
  simp only [raise_sum, Cloud.sum_mirrorDose, pull_insert_power, flip]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
