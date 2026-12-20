module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.ConeVolume

/-! The transverse spin projection is uniform on the unit ball. The
remaining two coordinates are given by an independent uniform phase
and the radius dictated by the projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory Set StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {i j : Fin N}

theorem joinSpin_preserving (h : i ≠ j) :
    MeasurePreserving (joinSpin h) ((discLaw i j).prod XY.uniform) (sphereLaw N) := by
  obtain ⟨c,hc⟩ := sphereLaw_proportional h
  have hc' := hc univ MeasurableSet.univ
  rw [measure_univ,preimage_univ,measure_univ,mul_one] at hc'
  refine ⟨(continuous_joinSpin h).measurable,Measure.ext fun A ha => ?_⟩
  rw [Measure.map_apply (continuous_joinSpin h).measurable ha,hc _ ha,← hc',one_mul]

theorem spinProj_preserving (h : i ≠ j) :
    MeasurePreserving (spinProj i j) (sphereLaw N) (discLaw i j) := by
  have he : spinProj i j ∘ joinSpin h = Prod.fst := by
    ext1 p
    exact spinProj_joinSpin h p.1 p.2
  refine ⟨(continuous_spinProj i j).measurable,?_⟩
  rw [← (joinSpin_preserving h).map_eq,Measure.map_map (continuous_spinProj i j).measurable
    (continuous_joinSpin h).measurable,he,Measure.map_fst_prod,measure_univ,one_smul]

theorem ae_disc_norm_lt (i j : Fin N) : ∀ᵐ u ∂discLaw i j, ‖u.val‖ < 1 := by
  rw [ae_iff,discLaw,smul_apply,smul_eq_mul,discVolume,
    comap_subtypeVal_apply measurableSet_closedBall]
  suffices volume (Subtype.val '' {u : Disc i j | ¬‖u.val‖ < 1}) = 0 by rw [this,mul_zero]
  apply measure_mono_null _ (Measure.addHaar_sphere_of_ne_zero _ (0 : Transverse i j) one_ne_zero)
  rintro _ ⟨u,hu,rfl⟩
  rw [Metric.mem_sphere,dist_zero_right]
  exact le_antisymm (disc_norm_le u) (not_lt.mp hu)

theorem ae_discRadius_pos (i j : Fin N) : ∀ᵐ u ∂discLaw i j, 0 < discRadius u :=
  (ae_disc_norm_lt i j).mono fun _ h => discRadius_pos h

theorem ae_coord_ne_zero (h : i ≠ j) : ∀ᵐ s ∂sphereLaw N, coord i j s ≠ 0 := by
  filter_upwards [(spinProj_preserving h).quasiMeasurePreserving.ae (ae_discRadius_pos i j)]
    with s hs
  have he := norm_coord_sq h s
  rw [← discRadius_sq] at he
  exact norm_ne_zero_iff.mp (ne_of_apply_ne (fun t : ℝ => t^2) (by
    simpa only [he,zero_pow (by decide : (2 : ℕ) ≠ 0)] using (sq_pos_of_pos hs).ne'))

variable (T : Type) [Fintype T]

abbrev discProduct (i j : Fin N) (T : Type) [Fintype T] : Measure (T → Disc i j) :=
  Measure.pi (fun _ => discLaw i j)

def joined (h : i ≠ j) (p : (T → Disc i j) × (T → Circle)) : T → Spin N :=
  fun t => joinSpin h (p.1 t,p.2 t)

omit [Fintype T] in
theorem continuous_joined (h : i ≠ j) : Continuous (joined T h) :=
  continuous_pi fun t => (continuous_joinSpin h).comp
    (((continuous_apply t).comp continuous_fst).prodMk ((continuous_apply t).comp continuous_snd))

theorem joined_preserving (h : i ≠ j) :
    MeasurePreserving (joined T h) ((discProduct i j T).prod (XY.product T)) (spinProduct N T) := by
  have hp := measurePreserving_pi (fun _ : T => (discLaw i j).prod XY.uniform)
    (fun _ => sphereLaw N) (f := fun _ => joinSpin h) (fun _ => joinSpin_preserving h)
  exact hp.comp ((measurePreserving_arrowProdEquivProdArrow _ _ T (fun _ => discLaw i j)
    (fun _ => XY.uniform)).symm _)

theorem integral_joined (h : i ≠ j) {F : (T → Spin N) → ℝ} (hF : Continuous F) :
    (∫ η, F η ∂spinProduct N T) =
      ∫ u, ∫ z, F (joined T h (u,z)) ∂XY.product T ∂discProduct i j T := by
  rw [← (joined_preserving T h).map_eq,
    integral_map (continuous_joined T h).measurable.aemeasurable hF.aestronglyMeasurable]
  exact integral_prod _ ((hF.comp (continuous_joined T h)).integrable_of_hasCompactSupport
    (.of_compactSpace _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
