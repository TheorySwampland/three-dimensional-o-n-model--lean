module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Causal

/-! Keep a fixed finite-dimensional probe on the past. Its
injectivity on homogeneous histories persists under small changes
of the two operators measured on the stationary arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

variable {E V U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {A : ℕ → E →L[ℝ] E} {T : Line E →L[ℝ] Line E}
    {F : V →L[ℝ] E} {C : V →L[ℝ] V} {r : E →L[ℝ] V}

def Separates (Z : Line V →L[ℝ] Line V) (P : Line V →L[ℝ] U) : Prop :=
  ∀ w : Line V, (∀ n ≤ (0:ℤ), Z w n = 0) → P w = 0 → ∀ n ≤ (0:ℤ), w n = 0

theorem separates_of_price (ht : Causal T A)
    {P : Line V →L[ℝ] U} {C₀ : V →L[ℝ] V} {r₀ : E →L[ℝ] V}
    {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ w : Line V, P w = 0 → ‖past w‖ ≤ B * ‖past (system T F C₀ r₀ w)‖)
    (he : B * ‖system T F C₀ r₀ - system T F C r‖ < 1) :
    Separates (system T F C r) P := by
  intro w hw hz
  apply past_zero
  by_contra! h
  have hx := (hh w hz).trans
    (mul_le_mul_of_nonneg_left (system_error ht F C₀ C r₀ r w hw) hB)
  rw [← mul_assoc] at hx
  exact (not_lt_of_ge hx) (mul_lt_of_lt_one_left h he)

theorem separates_near {I : Type*} {l : Filter I} {P : Line V →L[ℝ] U}
    {G : I → V →L[ℝ] V} {R : I → E →L[ℝ] V}
    (ht : Causal T A) (B : ℝ) (hB : 0 ≤ B)
    (hh : ∀ w : Line V, P w = 0 → ‖past w‖ ≤ B * ‖past (system T F C r w)‖)
    (hv : Tendsto (fun i => system T F (G i) (R i)) l (𝓝 (system T F C r))) :
    ∀ᶠ i in l, Separates (system T F (G i) (R i)) P := by
  have h := ((tendsto_const_nhds (x := system T F C r)).sub hv).norm.const_mul B
  rw [sub_self,norm_zero,mul_zero] at h
  filter_upwards [h.eventually_lt_const zero_lt_one] with i hi
  exact separates_of_price ht hB hh hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
