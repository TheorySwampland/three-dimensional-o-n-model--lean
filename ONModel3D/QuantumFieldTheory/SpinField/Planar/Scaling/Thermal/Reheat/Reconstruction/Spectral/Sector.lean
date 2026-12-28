module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Lattice

/-! Three charge orientations give the radial singlet, odd, and
equal-charge readings. Each orientation is measured on the same
temperature row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral

open Critical Critical.Interaction Collision Filter QFTInfra.Foundation
open Crossing (Sector pattern alternating reversed pairedCharge)
open Crossing.Mobius
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {Δ : ℝ} {ξ : ℂ}

def raw : Sector → ℂ → ℝ → Spacing → ℝ
  | .singlet, w, β, A =>
    (sample ![true,false,true,false] w β A + sample ![true,false,false,true] w β A) / 2
  | .odd, w, β, A =>
    (sample ![true,false,true,false] w β A - sample ![true,false,false,true] w β A) / 2
  | .charged, w, β, A => sample ![true,true,false,false] w β A

def ordinate (P : FieldLaw 2) (Δ : ℝ) : Sector → ℂ → ℝ
  | .singlet, w => (pattern (componentKernel P 4) Δ alternating w +
      pattern (componentKernel P 4) Δ reversed w) / 2
  | .odd, w => (pattern (componentKernel P 4) Δ alternating w -
      pattern (componentKernel P 4) Δ reversed w) / 2
  | .charged, w => pattern (componentKernel P 4) Δ pairedCharge w

theorem raw_limit (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) (g : Sector) (hξ : Interior ξ) :
    Tendsto (fun j => raw g ξ (b j) (a j)) atTop (𝓝 (ordinate P Δ g ξ)) := by
  have h₁ := sample_limit h hS hs ![true,false,true,false] hξ
  have h₂ := sample_limit h hS hs ![true,false,false,true] hξ
  have h₃ := sample_limit h hS hs ![true,true,false,false] hξ
  rw [show signs ![true,false,true,false] = alternating by funext i; fin_cases i <;> rfl] at h₁
  rw [show signs ![true,false,false,true] = reversed by funext i; fin_cases i <;> rfl] at h₂
  rw [show signs ![true,true,false,false] = pairedCharge by funext i; fin_cases i <;> rfl] at h₃
  cases g
  · exact (h₁.add h₂).div_const 2
  · exact (h₁.sub h₂).div_const 2
  · exact h₃

theorem continuous_points : Continuous points := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  fin_cases i <;> fin_cases k <;> simp [points,frame,point] <;> fun_prop

theorem continuous_ordinate (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) (g : Sector) (hξ : Interior ξ) :
    ContinuousAt (ordinate P Δ g) ξ := by
  obtain ⟨_,_,_,_,ha,_⟩ := h.canonical hS hs
  have ht (s : Fin 4 → ℝ) : ContinuousAt (pattern (componentKernel P 4) Δ s) ξ := by
    have hp : ContinuousAt (fun z : ℂ => (4 * ‖z‖) ^ (2 * Δ)) ξ :=
      (continuousAt_const.mul continuous_norm.continuousAt).rpow_const
        (.inl (mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hξ.1)))
    exact hp.tendsto.mul (tendsto_finsetSum _ fun l _ =>
      (((ha 4 l _ (injective hξ)).continuousAt.tendsto.comp
        (continuous_points.tendsto ξ))).const_mul (Crossing.polarization s l))
  cases g
  · exact ((ht alternating).add (ht reversed)).div_const 2
  · exact ((ht alternating).sub (ht reversed)).div_const 2
  · exact ht pairedCharge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral
end
