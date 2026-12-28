module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

/-! # A strict doubling ratio on the magnetic axis -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch

open Critical NonGaussian Threshold Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open Scaling Collision QFTInfra.Field.CorrelationFunction
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

private def mesh (n : ℕ) : Spacing :=
  ⟨((n:ℝ)+1)⁻¹, by show 0 < ((n:ℝ)+1)⁻¹; positivity⟩

private theorem vanishing : Vanishing mesh :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun _ : ℕ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop)

private theorem scaled (hg : GridLimit ν z (powerKernel Δ)) (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n => (z (mesh n)).val^2 * axial ν (m * (n+1)))
      atTop (𝓝 ((m:ℝ) ^ (-2*Δ))) := by
  let x : Point 2 := Pi.single 0 (m : ℝ)
  let u : ℕ → Site := fun n : ℕ => Pi.single 0 ((m * (n+1) : ℕ) : ℤ)
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hx : x ≠ 0 := by
    intro he
    exact hm'.ne' (by simpa [x] using congrFun he 0)
  have hu (n : ℕ) : latticePoint (mesh n).val (u n) = x := by
    funext i
    by_cases hi : i = 0
    · subst i
      have hp : 0 < (n:ℝ)+1 := by positivity
      simp only [latticePoint,mesh,u,x,Pi.single_eq_same]
      push_cast
      field_simp
    · simp [latticePoint,u,x,hi]
  have hz (n : ℕ) : latticePoint (mesh n).val 0 = 0 := by funext i; simp [latticePoint]
  have ht := hg x 0 hx mesh vanishing u (fun _ => 0)
    (tendsto_const_nhds.congr fun n => (hu n).symm)
    (tendsto_const_nhds.congr fun n => (hz n).symm)
  have he : powerKernel Δ x 0 = (m:ℝ)^(-2*Δ) := by
    simp [powerKernel,Critical.Interaction.radius,x,Pi.single_apply,
      Real.sqrt_sq hm'.le]
  simpa only [he,sub_zero,axial,u] using ht

/-- The strict magnetic dimension suffices to control the complete
longitudinal sum. No rate for convergence to the continuum is involved. -/
def Drops (ν : State) : Prop :=
  ∃ c : ℝ, 0 < c ∧ 2*c < 1 ∧ ∃ T : ℕ, ∀ n ≥ T, axial ν (2*n) ≤ c * axial ν n

theorem drops_of_grid (hg : GridLimit ν z (powerKernel Δ)) (hΔ : 1/2 < Δ) :
    Drops ν := by
  have h₁ := scaled hg 1 one_pos
  have h₂ := scaled hg 2 two_pos
  simp only [Nat.cast_one,Real.one_rpow,one_mul] at h₁
  simp only [Nat.cast_two] at h₂
  have hk : (2:ℝ)^(-2*Δ) < 1/2 := by
    refine (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (by linarith : -2*Δ < -1)).trans_eq ?_
    norm_num
  obtain ⟨c,hc,hc'⟩ := exists_between hk
  have ht := h₁.const_mul c
  rw [mul_one] at ht
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h₂.eventually_lt ht hc)
  refine ⟨c, (Real.rpow_pos_of_pos two_pos _).trans hc, by linarith, T+1, ?_⟩
  rintro (_|n) hn
  · omega
  have hu := hT n (by omega)
  rw [mul_left_comm c] at hu
  exact (lt_of_mul_lt_mul_left hu (sq_nonneg _)).le

theorem drops {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : Drops ν := by
  obtain ⟨_,hw,_⟩ := exists_regular_proxy hν hS h
  obtain ⟨_,_,_,hg⟩ := hw.normalize
  exact drops_of_grid hg h.lower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Pinch
end
