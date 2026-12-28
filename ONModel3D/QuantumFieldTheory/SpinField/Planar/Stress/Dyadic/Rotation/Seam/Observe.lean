module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Cell

/-! # Rounding a coordinate disk to the true lattice moment -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Real QFTInfra.Foundation

variable {N R C w μ : ℝ} {n : ℕ} {ν : Grid.Law} {l : Fin n → Fin 2}
    {g : (Fin n × Fin 3 → ℂ) → ℂ}

/-- The nearest-site convention used in the lattice point moment is
one of the admissible roundings, including at ties. -/
theorem Sampled.moment {x : Config 2 n}
    (h : Sampled N R (fun i : Fin n × Fin 3 => x i.1 i.2) (samples ν R w l) g C n μ)
    (hs : SampleReady C N R) :
    ‖g (fun i => (x i.1 i.2:ℂ)) - ((w * pointMoment ν R l x:ℝ):ℂ)‖ ≤ exp (-(3*N^9)) :=
  h.round hs (fun i => site R (x i.1) i.2) (fun i => site_error R (x i.1) i.2)

/-- Both real requirements for a local angle chart follow from the same
entire interpolation and its lattice deletion bound. -/
theorem Sampled.trace {x : Config 2 n} {t j : Fin 3} {h : t ≠ j} {s : ℝ} {v : ℂ}
    (hg : Sampled N R (targets h x s) (samples ν R w l) g C n μ)
    (hs : SampleReady C N R) (hv : g (fun i => (targets h x s i:ℂ)) = v) :
    Fits N R (targets h x s) (samples ν R w l) v ∧
      ‖v - ((w * pointMoment ν R l (Shear.rotate h s x):ℝ):ℂ)‖ ≤ exp (-(2*N^9)) := by
  rw [← hv]
  refine ⟨hg.fits hs, (Sampled.moment (x := Shear.rotate h s x) hg hs).trans ?_⟩
  have hp := hs.npos
  exact exp_le_exp.mpr (by linarith only [one_le_pow₀ (n := 9) hp])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
