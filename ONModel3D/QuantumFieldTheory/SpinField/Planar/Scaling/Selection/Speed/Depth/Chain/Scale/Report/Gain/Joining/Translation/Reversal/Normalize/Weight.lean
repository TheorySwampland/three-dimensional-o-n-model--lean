module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Analytic

/-! Weighted table comparison includes zero and the empty packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize

open Reference Finset Filter Metric
open scoped Classical Topology

variable {U : Finset Site} {t α : ℂ} {s : ℝ}
    {g f : Finset Site → ℂ} {Q G : ℂ → Finset Site → ℂ}
    {u : ℝ → Finset Site → ℂ} {a : ℝ → ℂ}

theorem origin (g : Finset Site → ℂ) (U : Finset Site) :
    evaluate (0:ℂ) g U = g ∅ := by
  unfold evaluate
  rw [sum_eq_single ∅]
  · simp
  · intro X _ hX
    rw [zero_pow (card_ne_zero.mpr (ne_empty_iff_nonempty.mp hX)),zero_smul]
  simp

theorem vacuum (hu : ∀ᶠ x : ℝ in 𝓝 0, evaluate (x:ℂ) (u x) U = 1)
    (he : ∀ᶠ x : ℝ in 𝓝 0, u x ∅ = a x) : a 0 = 1 := by
  have h := hu.self_of_nhds
  rw [Complex.ofReal_zero,origin,he.self_of_nhds] at h
  exact h

theorem weighted (h : ∀ X ⊆ U, t^X.card * g X = α * f X) :
    evaluate t g U = α * ∑ X ∈ U.powerset, f X := by
  rw [evaluate,mul_sum]
  exact sum_congr rfl fun X hX => h X (mem_powerset.mp hX)

theorem lifted (h : ∀ X ⊆ U, t^X.card * g X = α * (t^X.card * f X)) :
    evaluate t g U = α * evaluate t f U :=
  weighted (f := fun X => t^X.card * f X) h

theorem regular (h : Local t U G) : AnalyticAt ℂ (fun z => evaluate z (G z) U) t :=
  h.pressure

theorem of_div (ha : α ≠ 0) (h : t * (g U / α) = f U) :
    t * g U = α * f U := by
  rw [← h,mul_left_comm,mul_div_cancel₀ _ ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize
end
