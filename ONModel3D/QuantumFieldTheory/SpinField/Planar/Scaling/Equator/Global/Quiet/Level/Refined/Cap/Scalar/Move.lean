module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Initial

/-! Quarter tests transform without changing their angular
parameter under a simultaneous motion of the algebra and vacuum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open UniqueCFT.Modular Quarter
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant mem_conjugate)
open scoped Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : Motion H} {M N : VonNeumannAlgebra H} {Ω x y z : H}
    {A : H →L[ℂ] H} {a : ℝ}

omit [CompleteSpace H] in
theorem unique {V : ℝ → H →ₗᵢ[ℂ] H} (h₀ : ∀ x, V 0 x = x) (ha : 0 < a)
    (hy : Reach (fun t => V t) x y a) (hz : Reach (fun t => V t) x z a) : y = z := by
  obtain ⟨F,hd,hc,hb,he,hf⟩ := hy
  have h := Reach.value hd hc hb he hz ha le_rfl 0
  simpa only [hf,h₀] using h

theorem move (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (k : Cyclic N Ω) (k' : Cyclic N.commutant Ω)
    (hm : conjugate U M = N) (hu : U Ω = Ω)
    (e : Reach (fun t => unitary (standard h h') t) x y a) :
    Reach (fun t => unitary (standard k k') t) (U x) (U y) a := by
  obtain ⟨F,hd,hc,⟨C,hC⟩,he,hf⟩ := e
  have ht (t : ℝ) (v : H) :
      U (unitary (standard h h') t v) = unitary (standard k k') t (U v) := by
    rw [unitary_covariant h h' hm hu]
    change _ = U (unitary (standard h h') t (U.symm (U v)))
    rw [U.symm_apply_apply]
  let L := U.toContinuousLinearEquiv.toContinuousLinearMap
  exact ⟨L ∘ F,L.differentiable.comp_differentiableOn hd,L.continuous.comp_continuousOn hc,
    ⟨C,fun w hw hw' => (U.norm_map _).trans_le (hC w hw hw')⟩,
    fun t => (congrArg U (he t)).trans (ht t x),fun t => (congrArg U (hf t)).trans (ht t y)⟩

theorem test_move (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (k : Cyclic N Ω) (k' : Cyclic N.commutant Ω)
    (hm : conjugate U M = N) (hu : U Ω = Ω) (ha : A ∈ M) :
    U (test h h' A (π/2)) = test k k' (U.conjStarAlgEquiv A) (π/2) := by
  have hb : U.conjStarAlgEquiv A ∈ N := by
    rw [← hm]
    exact mem_conjugate.mpr (by rw [U.conjStarAlgEquiv.symm_apply_apply]; exact ha)
  have hv := Gap.reaches k k' hb
  have he : star (U.conjStarAlgEquiv A) Ω = U (star A Ω) := by
    rw [← map_star]
    change U (star A (U.symm Ω)) = _
    rw [show U.symm Ω = Ω from U.symm_apply_eq.mpr hu.symm]
  rw [he] at hv
  exact unique (V := fun t => (unitary (standard k k') t).toLinearIsometry)
    (fun _ => motion_zero ..) (half_pos Real.pi_pos)
    (move h h' k k' hm hu (Gap.reaches h h' ha)) hv

theorem start_move (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hm : conjugate U M = M) (hu : U Ω = Ω) (ha : A ∈ M.commutant) :
    U (Gap.start h h' A) = Gap.start h h' (U.conjStarAlgEquiv A) := by
  have he : conjugate U M.commutant = M.commutant := by rw [← conjugate_commutant,hm]
  have hd : Cyclic M.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
  simpa only [Gap.start,map_mul,map_star] using
    test_move h' hd h' hd he hu (mul_mem (star_mem ha) ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
