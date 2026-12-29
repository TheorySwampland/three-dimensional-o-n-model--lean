module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Frame.Annulus.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Annular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Phase

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open MeasureTheory UniqueCFT.Geometry.Wedge
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

variable {C X H K : Type*} [MeasurableSpace C] [MeasurableSpace X] [StandardBorelSpace X]
  [Nonempty X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Ω : H} {j : K →ₗᵢ[ℂ] H}

private theorem motion_conj (u : Motion H) (T : H →L[ℂ] H) :
    u.conjStarAlgEquiv T = u.toLinearIsometry.toContinuousLinearMap * T *
      star u.toLinearIsometry.toContinuousLinearMap := by
  change u.conjStarAlgEquiv T = (u : H →L[ℂ] H) * T * star (u : H →L[ℂ] H)
  rw [ContinuousLinearMap.star_eq_adjoint, u.adjoint_eq_symm]
  exact ContinuousLinearMap.ext fun _ => rfl

/-- Physical commutation of the two reset operators forces the phase relation
used in the annular conjugation. -/
theorem annular_of_phase (q : Chart (Fin 2) C X) (D : Reset.Table C X X)
    (hρ : D.ρ = q.base) (hμ : D.μ = q.slot 0) (hν : D.ν = q.slot 1)
    (e : Coordinates q Ω j) (A B : VonNeumannAlgebra H) (hAB : A ≤ B)
    (hA : ∀ s hs, e.U.conjStarAlgEquiv (q.side 1 s hs) ∈ A.commutant)
    (hB : ∀ s hs, e.U.conjStarAlgEquiv (q.side 0 s hs) ∈ B)
    {F : C × (Fin 2 → X) → Circle} {u : Motion H} (hF : Measurable F)
    (hu : u = rotate e.U F hF)
    (U V : Lp ℂ 2 D.law →L[ℂ] Lp ℂ 2 D.law)
    (hU : D.Acts U D.left) (hV : D.Acts V D.right)
    (hc : let E := (twoSlots q D hρ hμ hν).trans e.U
      Commute (u.conjStarAlgEquiv (E.conjStarAlgEquiv U)) (E.conjStarAlgEquiv V)) :
    conjugate u A ≤ B := by
  let Q := twoSlots q D hρ hμ hν
  let E := Q.trans e.U
  let Fℂ (z : C × (Fin 2 → X)) := (F z : ℂ)
  have hFℂ : Measurable Fℂ := Circle.measurable_coe.comp hF
  have bFℂ : ∃ K : ℝ, ∀ z, ‖Fℂ z‖ ≤ K := ⟨1, fun z => (Circle.norm_coe (F z)).le⟩
  let f (z : C × X × X) := (F (z.1, ![z.2.1, z.2.2]) : ℂ)
  have hf : Measurable f := hFℂ.comp twoSlotsCoords.symm.measurable
  have bf (z : C × X × X) : ‖f z‖ ≤ 1 := (Circle.norm_coe (F (z.1, ![z.2.1, z.2.2]))).le
  let M := multiplier D.law f hf ⟨1, bf⟩
  let N := multiplier q.law Fℂ hFℂ bFℂ
  have hM : Q.conjStarAlgEquiv.symm N = M := by
    simpa only [LinearIsometryEquiv.symm_conjStarAlgEquiv] using
      twoSlots_conj q D hρ hμ hν Fℂ hFℂ bFℂ
  have hphysical : E.conjStarAlgEquiv M = u.toLinearIsometry.toContinuousLinearMap := by
    rw [hu, rotate_conj]
    change (Q.trans e.U).conjStarAlgEquiv M = e.U.conjStarAlgEquiv N
    rw [LinearIsometryEquiv.conjStarAlgEquiv_trans, StarAlgEquiv.trans_apply]
    exact congrArg e.U.conjStarAlgEquiv
      ((congrArg Q.conjStarAlgEquiv hM).symm.trans (StarAlgEquiv.apply_symm_apply Q.conjStarAlgEquiv N))
  have hpull : E.conjStarAlgEquiv.symm u.toLinearIsometry.toContinuousLinearMap = M := by
    rw [← hphysical, StarAlgEquiv.symm_apply_apply]
  have hreset : Commute (M * U * M.adjoint) V := by
    change Commute (u.conjStarAlgEquiv (E.conjStarAlgEquiv U)) (E.conjStarAlgEquiv V) at hc
    have h := hc.map E.conjStarAlgEquiv.symm
    rw [motion_conj] at h
    simp only [map_mul, map_star, hpull, StarAlgEquiv.symm_apply_apply] at h
    simpa only [ContinuousLinearMap.star_eq_adjoint] using h
  apply annular e A B hAB hA hB hF hu
  have h := D.phase U V hU hV f hf bf hreset
  rw [hρ, hμ, hν] at h
  filter_upwards [h] with c hc
  filter_upwards [hc] with a ha
  filter_upwards [ha] with a' ha'
  filter_upwards [ha'] with b hb
  filter_upwards [hb] with b' hb'
  apply Circle.ext
  simpa only [f, Circle.coe_mul, Circle.coe_inv_eq_conj, starRingEnd_apply] using hb'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
