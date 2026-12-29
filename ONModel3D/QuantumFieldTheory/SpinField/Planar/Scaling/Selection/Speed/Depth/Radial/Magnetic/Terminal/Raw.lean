module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Field

/-! At every visit the actual record supplies degree zero. The retained
finite-depth graph supplies the positive degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic

open Meet.Weight

variable {ι Ω X V R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup R] [NormedSpace ℝ R]

def raw (S : Space Ω V R) (z : ι → V) (A : ι → ℝ) (n : ι → ℕ)
    (layers : ι → ℕ → FormalMultilinearSeries ℝ X V) (s : ι) :
    FormalMultilinearSeries ℝ X V :=
  fun i => if i = 0 then constFormalMultilinearSeries ℝ X (z s) i
    else (S.degree X i).mask (A s) (layers s (n s) i)

@[simp] theorem origin_raw (S : Space Ω V R) (z : ι → V) (A : ι → ℝ) (n : ι → ℕ)
    (layers : ι → ℕ → FormalMultilinearSeries ℝ X V) (s : ι) :
    Path.origin (raw S z A n layers s) = z s := by simp [Path.origin, raw]

theorem raw_pos (S : Space Ω V R) (z : ι → V) (A : ι → ℝ) (n : ι → ℕ)
    (layers : ι → ℕ → FormalMultilinearSeries ℝ X V) (s : ι) {i : ℕ} (hi : i ≠ 0) :
    raw S z A n layers s i = (S.degree X i).mask (A s) (layers s (n s) i) :=
  ite_eq_right hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic
end
