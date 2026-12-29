module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Word.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Trace

/-! The mixed overlap of the open thermal amplitudes closes to a transfer trace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

open Matrix
open scoped Kronecker
open Balance.Heat.Board

section Amplitude

variable {I J J' K O : Type} [Fintype J] [Fintype J'] [Fintype K] [Fintype O]
    (V : Matrix (I × K) (J × J) ℝ) (W : Matrix (I × K) (J' × J') ℝ)
    (U : O → Matrix J J ℝ) (U' : O → Matrix J' J' ℝ)

private theorem amplitude_entry (i j k l : I) :
    (Time.amplitude V U * (Time.amplitude W U')ᵀ) (i,j) (k,l) =
      (mix (Time.panel V i) (Time.panel W k) * mix U U' *
        (mix (Time.panel V j) (Time.panel W l))ᵀ * (mix U U')ᵀ).trace := by
  simp only [Matrix.mul_apply,transpose_apply,Time.amplitude,Matrix.of_apply,
    Fintype.sum_prod_type,mix,transpose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum,
    ← kroneckerMap_transpose,← mul_kronecker_mul,trace_kronecker]

variable [Fintype I]

theorem trace_amplitude :
    (Time.amplitude V U * (Time.amplitude W U')ᵀ).trace =
      (mix (fun y : I × K => Time.panel V y.1 y.2) (fun y => Time.panel W y.1 y.2) * mix U U' *
        (mix (fun y : I × K => Time.panel V y.1 y.2) (fun y => Time.panel W y.1 y.2))ᵀ *
        (mix U U')ᵀ).trace := by
  have h : (∑ i, mix (Time.panel V i) (Time.panel W i)) =
      mix (fun y : I × K => Time.panel V y.1 y.2) (fun y => Time.panel W y.1 y.2) := by
    simp only [mix,Fintype.sum_prod_type]
  rw [← h]
  conv_lhs => simp only [trace,diag_apply,Fintype.sum_prod_type]
  simp only [amplitude_entry,transpose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum]
  rw [Finset.sum_comm]

end Amplitude

variable {I J J' K : Type} [Fintype J] [DecidableEq J]

def openMat (A : I × K → Matrix J J ℝ) (L g : ℕ) :
    Matrix ((Fin L → I) × (Fin L → I))
      ((Fin g → I × K) × (Fin L → K) × (Fin g → I × K) × (Fin L → K)) ℝ :=
  Time.amplitude (Time.slab A L) (Time.interval A g)

variable [Fintype I] [Fintype K] [Fintype J'] [DecidableEq J']

theorem trace_openMat (A : I × K → Matrix J J ℝ) (B : I × K → Matrix J' J' ℝ)
    (L g : ℕ) (h : (mix A B).IsHermitian) :
    (openMat A L g * (openMat B L g)ᵀ).trace = ((mix A B)^(2*L+2*g)).trace := by
  have he (m : ℕ) : ((mix A B)^m)ᵀ = (mix A B)^m := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (h.pow m).eq
  unfold openMat
  rw [trace_amplitude]
  change ((mix (fun y => Matrix.of fun a b => Time.slab A L y (a,b))
      (fun y => Matrix.of fun a b => Time.slab B L y (a,b))) *
    mix (Time.interval A g) (Time.interval B g) *
    (mix (fun y => Matrix.of fun a b => Time.slab A L y (a,b))
      (fun y => Matrix.of fun a b => Time.slab B L y (a,b)))ᵀ *
    (mix (Time.interval A g) (Time.interval B g))ᵀ).trace = _
  rw [mix_slab,mix_interval,he L,he g,← pow_add,← pow_add,← pow_add,
    show L+g+L+g = 2*L+2*g by omega]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end
