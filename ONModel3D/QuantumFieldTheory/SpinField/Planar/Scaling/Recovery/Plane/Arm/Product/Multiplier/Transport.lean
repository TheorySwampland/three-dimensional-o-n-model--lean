module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Transport.Integral
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Side

/-! Intertwining the measurable restrictions along a measurable map
also intertwines all bounded complex multipliers along that map. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory
open scoped InnerProductSpace

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)

private theorem inner_multiplier (f : X → ℂ) (hf : Measurable f)
    (hb : ∃ K : ℝ, ∀ x, ‖f x‖ ≤ K) (x y : Lp ℂ 2 μ) :
    ⟪multiplier μ f hf hb x, y⟫_ℂ = ∫ z, star (f z) * ⟪x z, y z⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_ae μ f hf hb x] with z hz
  rw [hz]
  change ⟪f z • x z, y z⟫_ℂ = _
  rw [inner_smul_left]
  rfl

theorem transport_multiplier (φ : Y → X) (hφ : Measurable φ)
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν)
    (h : ∀ (s : Set X) (hs : MeasurableSet s),
      T.comp (cut μ s hs) = (cut ν (φ ⁻¹' s) (hφ hs)).comp T)
    (f : X → ℂ) (hf : Measurable f) (hb : ∃ K : ℝ, ∀ z, ‖f z‖ ≤ K) :
    T.comp (multiplier μ f hf hb) =
      (multiplier ν (f ∘ φ) (hf.comp hφ)
        (by obtain ⟨K, hK⟩ := hb; exact ⟨K, fun z => hK (φ z)⟩)).comp T := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right T, inner_multiplier, inner_multiplier]
  have hcut (s : Set X) (hs : MeasurableSet s) :
      (∫ z in s, ⟪x z, (T.adjoint y) z⟫_ℂ ∂μ) =
        ∫ z in φ ⁻¹' s, ⟪(T x) z, y z⟫_ℂ ∂ν := by
    have ht := DFunLike.congr_fun (h s hs) x
    change T (cut μ s hs x) = cut ν (φ ⁻¹' s) (hφ hs) (T x) at ht
    calc
      _ = ⟪cut μ s hs x, T.adjoint y⟫_ℂ := (inner_cut μ s hs x (T.adjoint y)).symm
      _ = ⟪T (cut μ s hs x), y⟫_ℂ := T.adjoint_inner_right _ _
      _ = ⟪cut ν (φ ⁻¹' s) (hφ hs) (T x), y⟫_ℂ := congrArg (fun w => ⟪w, y⟫_ℂ) ht
      _ = _ := inner_cut ν (φ ⁻¹' s) (hφ hs) (T x) y
  have hstar : Measurable (fun z => star (f z)) := continuous_star.measurable.comp hf
  have hb_star : ∃ K : ℝ, ∀ z, ‖star (f z)‖ ≤ K := by simpa only [norm_star] using hb
  exact integral_transport hφ (L2.integrable_inner x (T.adjoint y))
    (L2.integrable_inner (T x) y) hcut hstar hb_star

theorem commute_multiplier (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (h : ∀ (s : Set X) (hs : MeasurableSet s), Commute T (cut μ s hs))
    (f : X → ℂ) (hf : Measurable f) (hb : ∃ K : ℝ, ∀ z, ‖f z‖ ≤ K) :
    Commute T (multiplier μ f hf hb) :=
  transport_multiplier μ μ id measurable_id T (fun s hs => (h s hs).eq) f hf hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
