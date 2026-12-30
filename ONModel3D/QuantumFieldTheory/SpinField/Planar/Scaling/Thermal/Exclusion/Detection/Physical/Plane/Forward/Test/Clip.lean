module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Oracle

/-! Clip all joint scores at the same level before using the
forecast. The tail is charged once for each of the two laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open scoped Classical Topology

variable {S T : Type} [Fintype S] [Fintype T] {A K Y : Set Site}
    {Z : S → Reading} {R F : S → T → Reading} {V : Reading}
    {g : Patch.Spin → T} {d c M : ℝ}
    [MeasurableSpace T] [MeasurableSingletonClass T]

theorem forecast_clip (hg : Measurable g) (hz : Split Z) (hr : ∀ s, Split (R s))
    (h : ∀ G : S → T → Reading, (∀ s i, Measurable (G s i)) →
      (∀ s i, DependsOn (G s i) A) → (∀ s i σ, |G s i σ| ≤ 1) →
        |∫ σ, discrepancy g Z R G σ ∂vacuum| ≤ d)
    (hc : 0 < c) (hM : 0 < M) (hv : Valid V) (ha : DependsOn V A)
    (hf : ∀ s i, Measurable (F s i)) (hs : ∀ s i, DependsOn (F s i) A)
    (hb : ∀ s i σ, |F s i σ| ≤ V σ) :
    c * |∫ σ, discrepancy g Z R F σ ∂vacuum| ≤
      M*d + 2*(c * ∫ σ, V σ * above M c V σ ∂vacuum) := by
  let T := above M c V
  have ht := above_valid M c hv
  let W := fun σ => (c/M) * (1 - T σ)
  let G := fun s i σ => W σ * F s i σ
  have hw : Measurable W :=
    measurable_const.mul (measurable_const.sub ht.1)
  have hd : DependsOn W A := fun _ _ he =>
    congrArg (fun t => (c/M) * (1-t)) (above_on M c ha he)
  have hG (s i) : Measurable (G s i) := hw.mul (hf s i)
  have hB (s i σ) : |G s i σ| ≤ 1 := by
    by_cases he : M < c * V σ
    · simp [G,W,T,above,Set.indicator,he]
    have h₀ : W σ = c/M := by simp [W,T,above,Set.indicator,he]
    rw [show G s i σ = W σ * F s i σ from rfl,abs_mul,h₀,abs_of_pos (div_pos hc hM),
      div_mul_eq_mul_div,(div_le_one hM)]
    exact (mul_le_mul_of_nonneg_left (hb _ _ _) hc.le).trans (le_of_not_gt he)
  have hh := h G hG (fun s i _ _ he => congrArg₂ (· * ·) (hd he) (hs s i he)) hB
  have hi := discrepancy_int hg hz hr hf (fun s i σ => (hb s i σ).trans (hv.2 σ).2)
  have hj := discrepancy_int hg hz hr hG hB
  have h₁ (σ) :
      |c * discrepancy g Z R F σ - M * discrepancy g Z R G σ| ≤
        2 * (c * (V σ * T σ)) := by
    rw [show discrepancy g Z R G σ = W σ * discrepancy g Z R F σ from
      discrepancy_mul g Z R F W σ]
    by_cases he : M < c * V σ
    · have h₀ : T σ = 1 := by simp [T,above,he]
      dsimp only [W]
      rw [h₀,sub_self,mul_zero,zero_mul,mul_zero,sub_zero,abs_mul,abs_of_pos hc,
        mul_one,mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left (discrepancy_bound hz hr σ fun s i => hb s i σ) hc.le
    have h₀ : T σ = 0 := by simp [T,above,he]
    dsimp only [W]
    rw [h₀,sub_zero,mul_one,← mul_assoc M,mul_div_cancel₀ _ hM.ne',sub_self,abs_zero,
      mul_zero,mul_zero,mul_zero]
  have hl := (abs_integral_le_integral_abs (μ := vacuum)
    (f := fun σ => c * discrepancy g Z R F σ - M * discrepancy g Z R G σ)).trans
      (integral_mono ((hi.const_mul c).sub (hj.const_mul M)).abs
        ((((hv.mul ht).int vacuum).const_mul c).const_mul 2) h₁)
  rw [integral_sub (hi.const_mul c) (hj.const_mul M),integral_const_mul,
    integral_const_mul,integral_const_mul,integral_const_mul] at hl
  have h₂ := mul_le_mul_of_nonneg_left hh hM.le
  have hz' (a b : ℝ) : |a| ≤ |b| + |a - b| := by
    have h₃ := abs_add_le b (a-b)
    rw [add_comm b (a-b),sub_add_cancel] at h₃
    exact h₃
  have hj' := hz' (c * ∫ σ, discrepancy g Z R F σ ∂vacuum)
    (M * ∫ σ, discrepancy g Z R G σ ∂vacuum)
  rw [abs_mul,abs_of_pos hc,abs_mul,abs_of_pos hM] at hj'
  exact hj'.trans (add_le_add h₂ hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
