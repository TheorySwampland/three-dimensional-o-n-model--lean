module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Pairing

/-! The exchange only needs the integrated asymptotic at large
source. All assumptions near zero and at finite intensity stay
pointwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open scoped Topology

open Peak.Curvature (Pairing response)

structure WeakPair (K D : ℝ → Point 2 → ℝ) (d U : ℝ) : Prop where
  positive : 0 < d
  measurable : ∀ T > 0, Measurable (K T) ∧ Measurable (D T)
  derivative : ∀ T > 0, ∀ x ≠ 0, HasDerivAt (fun t => K t x) (D T x) T
  vacuum_limit : ∀ x ≠ 0, Tendsto (fun T => K T x) (𝓝[>] 0) (𝓝 (vacuum U x))
  weak : ∃ C η : ℝ, 0 < η ∧ ∀ᶠ T in 𝓝[>] (0 : ℝ), ∀ x ≠ 0,
    |K T x - vacuum U x| ≤ C * contactWeight η (radius x)
  regular : ∀ T > 0, ∃ (C η : ℝ) (V : Set ℝ), 0 < η ∧ V ∈ 𝓝 T ∧ V ⊆ Ioi 0 ∧
    (∀ x ≠ 0, |K T x - vacuum U x| ≤ C * contactWeight η (radius x)) ∧
    ∀ t ∈ V, ∀ x ≠ 0, |D t x| ≤ C * contactWeight η (radius x)
  strong : ∃ B : ℝ, Tendsto (fun T : ℝ => sourceIntegral U K T - B * T ^ (1 / d)) atTop (𝓝 0)

variable {K D : ℝ → Point 2 → ℝ} {d U : ℝ} (h : WeakPair K D d U)

include h

theorem WeakPair.slope {T : ℝ} (hT : 0 < T) :
    Integrable (variation (D T)) ∧
    HasDerivAt (sourceIntegral U K) (∫ x, variation (D T) x) T := by
  obtain ⟨C,η,V,hη,hV,hv,hK,hb⟩ := h.regular T hT
  exact sourceIntegral_derivative hV hη (fun t ht => (h.measurable t (hv ht)).1)
    (h.measurable T hT).2 hK hb fun t ht => h.derivative t (hv ht)

theorem WeakPair.pairing : Pairing (sourceIntegral U K) d U := by
  obtain ⟨C,η,hη,hb⟩ := h.weak
  exact ⟨h.positive,fun _ hT => (h.slope hT).2.differentiableAt,
    weak_source_limit hη (by filter_upwards [self_mem_nhdsWithin] with T hT using (h.measurable T hT).1)
      hb h.vacuum_limit,h.strong⟩

theorem WeakPair.response_eq {s : ℝ} (hs : 0 < s) :
    response (sourceIntegral U K) d s = s ^ (3 / 2 : ℝ) *
      ∫ x, (-d * s ^ (-(d / 2))) * variation (D (s ^ (-(d / 2)))) x := by
  rw [response,(h.slope (rpow_pos_of_pos hs (-(d / 2)))).2.deriv,integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
