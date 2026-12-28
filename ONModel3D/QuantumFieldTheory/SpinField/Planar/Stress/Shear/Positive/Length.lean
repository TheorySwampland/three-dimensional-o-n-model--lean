module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Coefficient

/-! At zero shear every bounded magnetic test loses all dependence
on the orientation and the common center of a magnetic pair with
fixed separation. Only the even part of the reading is tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


variable {p q x y : Point 2} {r : ℝ} {F : ScalarPair}

/-- A common perpendicular to the first axis and an arbitrary
direction, as in the Ising shear frame reduction. -/
theorem common_north (u : Direction) :
    ∃ w : Direction, u.val ⬝ᵥ w.val = 0 ∧ north.val ⬝ᵥ w.val = 0 := by
  by_cases h : u.val 1 = 0
  · exact ⟨east, by simp [east, dotProduct, Fin.sum_univ_three, h], north_east⟩
  let v : Point 2 := ![0,u.val 2,-u.val 1]
  have hv : v ≠ 0 := fun e => h (neg_eq_zero.mp (congrFun e 2))
  have hr := radius_pos hv
  have hu : u.val ⬝ᵥ v = 0 := by
    simp [v, dotProduct, Fin.sum_univ_three]
    ring
  have hn : north.val ⬝ᵥ v = 0 := StressTensor.TwoPoint.axis_dot _
  refine ⟨⟨(radius v)⁻¹ • v, ?_⟩, ?_, ?_⟩
  · rw [radius_smul (inv_pos.mpr hr).le, inv_mul_cancel₀ hr.ne']
  · exact (dotProduct_smul _ _ _).trans (by rw [hu, smul_zero])
  · exact (dotProduct_smul _ _ _).trans (by rw [hn, smul_zero])

theorem Accessible.along_north (hf : Accessible K Δ F)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0)) (hr : 0 < r) (u : Direction) :
    F (r • u.val) (-(r • u.val)) = F (r • north.val) (-(r • north.val)) := by
  obtain ⟨w, hu, hn⟩ := common_north u
  exact (hf.orthogonal hc hb hr hu).trans (hf.orthogonal hc hb hr hn).symm

theorem Accessible.at_radius (hf : Accessible K Δ F)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0))
    (hp : Proper p q) :
    F p q = F (radius (half p q) • north.val) (-(radius (half p q) • north.val)) := by
  have hr := radius_pos (half_ne hp.2.2)
  let u : Direction := ⟨(radius (half p q))⁻¹ • half p q, by
    rw [radius_smul (inv_pos.mpr hr).le, inv_mul_cancel₀ hr.ne']⟩
  have hu : radius (half p q) • u.val = half p q := smul_inv_smul₀ hr.ne' _
  have he := hf.along_north (magneticExtension_conformal hν hS h) hb hr u
  rw [hu] at he
  exact (hf.center hν hS h hp).trans he

theorem Accessible.equal_length (hf : Accessible K Δ F)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hb : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 0))
    (hp : Proper p q) (hx : Proper x y) (he : radius (half p q) = radius (half x y)) :
    F p q = F x y := by
  rw [hf.at_radius hν hS h hb hp, he, ← hf.at_radius hν hS h hb hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
