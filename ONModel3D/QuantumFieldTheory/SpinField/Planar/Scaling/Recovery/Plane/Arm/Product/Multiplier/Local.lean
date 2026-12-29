module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Side

/-! Commutation with restrictions of a local record implies commutation with
every bounded multiplier of that record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory
open scoped InnerProductSpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem commute_local (ν : Measure Y) (φ : Y → X) (hφ : Measurable φ)
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)
    (h : ∀ (s : Set X) (hs : MeasurableSet s), Commute T (cut ν (φ ⁻¹' s) (hφ hs)))
    (f : X → ℂ) (hf : Measurable f) (hb : ∃ K : ℝ, ∀ x, ‖f x‖ ≤ K) :
    Commute T (multiplier ν (f ∘ φ) (hf.comp hφ)
      (by obtain ⟨K, hK⟩ := hb; exact ⟨K, fun z => hK (φ z)⟩)) := by
  change T * _ = _ * T
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change ⟪T (multiplier ν (f ∘ φ) (hf.comp hφ) _ x), y⟫_ℂ =
    ⟪multiplier ν (f ∘ φ) (hf.comp hφ) _ (T x), y⟫_ℂ
  rw [← T.adjoint_inner_right, inner_multiplier, inner_multiplier]
  let a (z : Y) := ⟪x z, (T.adjoint y) z⟫_ℂ
  let b (z : Y) := ⟪(T x) z, y z⟫_ℂ
  let g (z : X) := star (f z)
  have ha : Integrable a ν := L2.integrable_inner x (T.adjoint y)
  have hbi : Integrable b ν := L2.integrable_inner (T x) y
  have hg : Measurable g := continuous_star.measurable.comp hf
  obtain ⟨K, hK⟩ := hb
  have hKg (z : X) : ‖g z‖ ≤ K := by simpa only [g, norm_star] using hK z
  have hcut (s : Set X) (hs : MeasurableSet s) : (∫ z in φ ⁻¹' s, a z - b z ∂ν) = 0 := by
    rw [integral_sub ha.integrableOn hbi.integrableOn,
      (commute_iff_integrals ν T _ (hφ hs)).mp (h s hs) x y, sub_self]
  have hzero : (∫ z, g (φ z) * (a z - b z) ∂ν) = 0 := by
    have he := integral_transport (μ := (0 : Measure X)) (u := fun _ => (0 : ℂ))
      (v := fun z => a z - b z) hφ (integrable_zero X ℂ 0) (ha.sub hbi)
      (fun s hs => by rw [integral_zero, hcut s hs]) hg ⟨K, hKg⟩
    simpa only [mul_zero, integral_zero] using he.symm
  have hga : Integrable (fun z => g (φ z) * a z) ν :=
    ha.bdd_mul (hg.comp hφ).aestronglyMeasurable (c := K) (.of_forall fun z => hKg (φ z))
  have hgb : Integrable (fun z => g (φ z) * b z) ν :=
    hbi.bdd_mul (hg.comp hφ).aestronglyMeasurable (c := K) (.of_forall fun z => hKg (φ z))
  change (∫ z, g (φ z) * a z ∂ν) = ∫ z, g (φ z) * b z ∂ν
  rw [← sub_eq_zero, ← integral_sub hga hgb]
  simpa only [mul_sub] using hzero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
