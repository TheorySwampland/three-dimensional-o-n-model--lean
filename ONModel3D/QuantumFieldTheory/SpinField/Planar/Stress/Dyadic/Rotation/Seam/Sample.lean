module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! # Quarter turns of magnetic samples -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {t j : Fin 3} {n : ℕ}

def targets (h : t ≠ j) (x : Config 2 n) (θ : ℝ) (i : Fin n × Fin 3) : ℝ :=
  Shear.rotate h θ x i.1 i.2

def samples (ν : Grid.Law) (R w : ℝ) (l : Fin n → Fin 2) (p : Fin n × Fin 3 → ℤ) : ℂ :=
  ↑(w * (magneticUnit ν R ^ n * spinMoment ν l (fun i j => p (i,j))))

def quarterAction {K : Type} [Neg K] (t j : Fin 3) (z : Fin n × Fin 3 → K)
    (i : Fin n × Fin 3) : K :=
  if i.2 = j then -z (i.1,Equiv.swap t j i.2) else z (i.1,Equiv.swap t j i.2)

theorem samples_quarter {ν : Grid.Law} (hν : IsFreeBoundaryState betaChi ν)
    (R w : ℝ) (l : Fin n → Fin 2) (t j : Fin 3) (p : Fin n × Fin 3 → ℤ) :
    samples ν R w l (quarterAction t j p) = samples ν R w l p := by
  let ε (i : Fin 3) : ℤ := if i = j then -1 else 1
  have hε (i : Fin 3) : ε i = 1 ∨ ε i = -1 := by unfold ε; split <;> simp
  have hm := (Threshold.reflected hν).1.cubic (Equiv.swap t j) ε hε
  have hi := integral_map hm.aemeasurable
    (continuous_spinProduct l (fun i k => p (i,k))).aestronglyMeasurable
  rw [hm.map_eq] at hi
  have he (i : Fin n) : (fun k => quarterAction t j p (i,k)) =
      signedPermutation (Equiv.swap t j) ε (fun k => p (i,k)) := by
    funext k
    simp only [quarterAction, signedPermutation, ε]
    split <;> simp
  unfold samples spinMoment
  simp only [he]
  rw [hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
