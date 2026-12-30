module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Wall
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Field
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation

/-! Replace a transverse spin by its prediction from the wall while
testing against an arbitrary continuous exterior reading. Conjugating
the angles reverses the sign of this prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open NonGaussian MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap Stress.Fixed.Gap.Pressure
open Profile (sine wall wall_depends)
open Sphere.Barrier (Shell.weight)

variable {Ω D : Finset Site} {s : ℕ} {x : Site}

private theorem wall_conjugate (s : ℕ) (x : Site) (σ : SpinConfiguration 2) :
    wall s x (rotateConfig XY.spinConjugation σ) = -wall s x σ := by
  change resample betaChi (move x (box s)) (observe (sine x)) (rotateConfig XY.spinConjugation σ) =
    -resample betaChi (move x (box s)) (observe (sine x)) σ
  rw [rotate_resample,← integral_updateLaw,← integral_updateLaw,← integral_neg]
  refine integral_congr_ae (.of_forall fun τ => ?_)
  change (rotateSpin XY.spinConjugation (τ x)).val 1 = -(τ x).val 1
  rw [← Harmonic.Magnetic.im_point,← Harmonic.Magnetic.im_point,XY.point_conjugation]
  simp [XY.im]

theorem wall_odd (hΩ : neighborhood (move x (box s)) ⊆ Ω) (z : ↥Ω → Circle) :
    sample Ω (wall s x) z⁻¹ = -sample Ω (wall s x) z := by
  let σ := fillRegion Ω (exterior 0) ((XY.points ↥Ω).symm z)
  refine Eq.trans ?_ (wall_conjugate s x σ)
  apply wall_depends
  intro i hi
  change fillRegion Ω (exterior 0) ((XY.points ↥Ω).symm z⁻¹) i =
    rotateSpin XY.spinConjugation (fillRegion Ω (exterior 0) ((XY.points ↥Ω).symm z) i)
  rw [fillRegion,fillRegion,dite_eq_left (hΩ hi),dite_eq_left (hΩ hi)]
  apply XY.point.injective
  change XY.point (XY.point.symm (z ⟨i,hΩ hi⟩)⁻¹) =
    XY.point (rotateSpin XY.spinConjugation (XY.point.symm (z ⟨i,hΩ hi⟩)))
  rw [XY.point_conjugation,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]

private def outer (Ω : Finset Site) (a : Site → ℝ) (G : C(SpinConfiguration 2,ℝ)) :
    C(SpinConfiguration 2,ℝ) :=
  ⟨fun σ => G σ * Real.exp (∑ j : ↥Ω, a j.val * Screen.Dose.coord j.val σ),
    G.continuous.mul (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (Screen.Dose.coord j.val).continuous).rexp⟩

theorem sample_sine (i : ↥Ω) (z : ↥Ω → Circle) :
    sample Ω (observe (sine i.val)) z = XY.im (z i) := by
  obtain ⟨η,rfl⟩ := (XY.points ↥Ω).surjective z
  rw [FixedCenter.Large.Plane.im_points]
  change (fillRegion Ω (exterior 0) ((XY.points ↥Ω).symm (XY.points ↥Ω η)) i.val).val 1 = _
  rw [Homeomorph.symm_apply_apply,fillRegion,dite_eq_left i.property]

private theorem sample_outer (Ω : Finset Site) (a : Site → ℝ) (G : C(SpinConfiguration 2,ℝ)) :
    sample Ω (outer Ω a G) = sample Ω G * Pressure.field a := by
  funext z
  change sample Ω G z * Real.exp (∑ j : ↥Ω, a j.val * sample Ω (Screen.Dose.coord j.val) z) = _
  simp only [Screen.Dose.coord_sample]
  rfl

private theorem outer_fill (Ω : Finset Site) {a : Site → ℝ} {G : C(SpinConfiguration 2,ℝ)}
    (ha : ∀ y ∈ D, a y = 0) (hg : DependsOn G (D : Set Site)ᶜ)
    (σ : SpinConfiguration 2) (η : Pattern 2 D) :
    outer Ω a G (fillRegion D σ η) = outer Ω a G σ := by
  have he : G (fillRegion D σ η) = G σ := by
    apply hg
    intro y hy
    exact dite_eq_right (show y ∉ D from hy)
  refine congrArg₂ (· * ·) he
    (congrArg Real.exp (Finset.sum_congr rfl fun j _ => ?_))
  by_cases hj : j.val ∈ D
  · rw [ha _ hj,zero_mul,zero_mul]
  · exact congrArg (fun t : Spin 2 => a j.val * t.val 0) (dite_eq_right hj)

theorem wall_average (o i : ↥Ω) {a : Site → ℝ} {G : C(SpinConfiguration 2,ℝ)}
    (hΩ : neighborhood (move i.val (box s)) ⊆ Ω)
    (ha : ∀ y ∈ move i.val (box s), a y = 0)
    (hG : DependsOn G (Ω : Set Site))
    (hg : DependsOn G (move i.val (box s) : Set Site)ᶜ) :
    Twist.average (Shell.weight o Ω a) (sample Ω (wall s i.val) * sample Ω G) =
      Twist.average (Shell.weight o Ω a) ((fun z => XY.im (z i)) * sample Ω G) := by
  have hf := Sphere.Barrier.Shell.ferro o Ω (le_refl (0 : Site → ℝ))
  have hw : induced betaChi o Ω = Shell.weight o Ω (0 : Site → ℝ) := by
    funext z
    simp [Shell.weight,Pressure.field]
  have hd (F : C(SpinConfiguration 2,ℝ)) (h : DependsOn F (Ω : Set Site)) :
      Twist.average (induced betaChi o Ω) (sample Ω F * sample Ω G * Pressure.field a) =
        ∫ σ, (F * outer Ω a G) σ ∂(volumeLaw betaChi Ω 0 (exterior 0)).toMeasure := by
    rw [← average_induced betaChi o (Finset.Subset.refl Ω) (F * outer Ω a G).continuous]
    · congr 1
      rw [mul_assoc,← sample_outer]
      rfl
    · intro σ τ he
      refine congrArg₂ (· * ·) (h he) (congrArg₂ (· * ·) (hG he)
        (congrArg Real.exp (Finset.sum_congr rfl fun j _ => ?_)))
      exact congrArg (fun t : Spin 2 => a j.val * t.val 0) (he j.val j.property)
  have hs : (fun z : ↥Ω → Circle => XY.im (z i)) = sample Ω (observe (sine i.val)) :=
    funext fun z => (sample_sine i z).symm
  rw [Shell.weight,average_tilt (hw ▸ hf.continuous) (hw ▸ hf.pos),
    average_tilt (hw ▸ hf.continuous) (hw ▸ hf.pos),hs,
    hd _ ((wall_depends s i.val).mono (Finset.coe_subset.mpr hΩ)),
    hd _ (fun σ τ he => congrArg (fun t : Spin 2 => t.val 1) (he i.val i.property)),
    integral_resample_of_interior betaChi hΩ 0 (exterior 0) (observe (sine i.val) * outer Ω a G)]
  congr 1
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact (ExternalField.resample_mul_exterior _ _ _ _ (outer_fill Ω ha hg) σ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
