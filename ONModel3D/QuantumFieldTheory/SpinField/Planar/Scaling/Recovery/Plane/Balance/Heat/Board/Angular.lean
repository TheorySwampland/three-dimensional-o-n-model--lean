module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Angular.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Norm

/-! The real transfer on the canonical angular grid computes the thermal trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board

open Matrix
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Matrix.Norms.L2Operator

private theorem norm_map_ofReal {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) : ‖A‖ = ‖A.map Complex.ofReal‖ := by
  apply le_antisymm ?_ (Wave.norm_complex_le A)
  rw [← Matrix.l2_opNorm_toEuclideanCLM A]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  let real := toEuclideanCLM (n := I) (𝕜 := ℝ) A
  let complex := toEuclideanCLM (n := I) (𝕜 := ℂ) (A.map Complex.ofReal)
  let embed (v : EuclideanSpace ℝ I) : EuclideanSpace ℂ I :=
    WithLp.toLp 2 fun i => (v i : ℂ)
  have hn (v : EuclideanSpace ℝ I) : ‖embed v‖ = ‖v‖ := by
    simp only [EuclideanSpace.norm_eq, embed, Complex.norm_real]
  intro v
  have hm : complex (embed v) = embed (real v) := by
    apply PiLp.ext
    intro i
    change (complex (embed v)).ofLp i = Complex.ofReal ((real v).ofLp i)
    simp only [complex, real, ofLp_toEuclideanCLM]
    change (∑ j, Complex.ofRealHom (A i j) * Complex.ofRealHom (v j)) =
      Complex.ofRealHom (∑ j, A i j * v j)
    simp only [map_sum, map_mul]
  have h := complex.le_opNorm (embed v)
  rw [hm, hn, hn] at h
  simpa only [complex, Matrix.l2_opNorm_toEuclideanCLM] using h

variable {X : Type*} [Fintype X]

/-- The real transfer matrix for the canonical finite angular grid. -/
def transfer (n : ℕ) (f g : X → X) :
    Matrix (Pressure.Thermal.Matrix.Layer X n) (Pressure.Thermal.Matrix.Layer X n) ℝ :=
  Kernel.transfer betaChi (Angular.canonical n) f g

theorem transfer_posSemidef (n : ℕ) (f g : X → X) : (transfer n f g).PosSemidef :=
  Kernel.transfer_posSemidef betaChi_pos.le _ _ _

variable [DecidableEq X]

theorem transfer_trace (n : ℕ) (L : ℕ+) (f g : X → X) :
    ((transfer n f g) ^ L.val).trace = Pressure.Thermal.Matrix.Z n L f g := by
  change ((transfer n f g) ^ L.val).trace =
    (((transfer n f g).map Complex.ofRealHom) ^ L.val).trace.re
  rw [← Matrix.map_pow, ← AddMonoidHom.map_trace Complex.ofRealHom]
  exact (Complex.ofReal_re _).symm

theorem transfer_norm (n : ℕ) (f g : X → X) :
    ‖transfer n f g‖ = ‖Pressure.Thermal.Matrix.transfer n f g‖ :=
  norm_map_ofReal (transfer n f g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board
end
