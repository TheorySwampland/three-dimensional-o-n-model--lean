module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Local

/-! Operators that commute with the restrictions along a map commute with every
measurable multiplier along this map, bounded or not. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
  (cut cut_ae multiplier multiplier_ae commute_local)
open MeasureTheory Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}

/-- An operator commuting with the restrictions along a map commutes with every
multiplier along this map, also with an unbounded one. -/
theorem pull {S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {b : X → Y} (hb : Measurable b)
    (hc : ∀ F hF, Commute S (cut μ (b ⁻¹' F) (hb hF))) {H : Y → ℂ} (hH : Measurable H)
    {v w : Lp ℂ 2 μ} (h : ⇑w =ᵐ[μ] fun z => H (b z) * v z) : ⇑(S w) =ᵐ[μ] fun z => H (b z) * S v z := by
  let F (n : ℕ) : Set Y := {y | ‖H y‖ ≤ n}
  have hF (n : ℕ) : MeasurableSet (F n) := measurableSet_le hH.norm measurable_const
  let K (n : ℕ) : Y → ℂ := (F n).indicator H
  have hin (n : ℕ) (y : Y) (hy : y ∈ F n) : K n y = H y := indicator_of_mem hy H
  have hout (n : ℕ) (y : Y) (hy : y ∉ F n) : K n y = 0 := indicator_of_notMem hy H
  have hK (n : ℕ) : Measurable (K n) := hH.indicator (hF n)
  have hB (n : ℕ) : ∃ C : ℝ, ∀ y, ‖K n y‖ ≤ C := ⟨n, fun y => by
    by_cases hy : y ∈ F n
    · rw [hin n y hy]
      exact hy
    · rw [hout n y hy, norm_zero]
      exact n.cast_nonneg⟩
  let M (n : ℕ) := multiplier μ (K n ∘ b) ((hK n).comp hb)
    (by obtain ⟨C, hC⟩ := hB n; exact ⟨C, fun z => hC (b z)⟩)
  have he (n : ℕ) : cut μ _ (hb (hF n)) (S w) = M n (S v) := by
    have h₁ : cut μ _ (hb (hF n)) (S w) = S (cut μ _ (hb (hF n)) w) :=
      (DFunLike.congr_fun (hc _ (hF n)).eq w).symm
    have h₂ : S (M n v) = M n (S v) :=
      DFunLike.congr_fun (commute_local μ b hb S hc (K n) (hK n) (hB n)).eq v
    rw [h₁, ← h₂]
    congr 1
    apply Lp.ext
    filter_upwards [h, cut_ae μ _ (hb (hF n)) w, multiplier_ae μ (K n ∘ b) ((hK n).comp hb) _ v] with z h₃ h₄ h₅
    rw [h₄, h₅]
    by_cases hz : z ∈ b ⁻¹' F n
    · rw [indicator_of_mem hz, h₃, Function.comp_apply, hin _ _ hz]
    · rw [indicator_of_notMem hz, Function.comp_apply, hout _ _ hz, zero_mul]
  filter_upwards [ae_all_iff.mpr fun n => cut_ae μ _ (hb (hF n)) (S w),
    ae_all_iff.mpr fun n => multiplier_ae μ (K n ∘ b) ((hK n).comp hb) _ (S v)] with z h₁ h₂
  obtain ⟨n, hn⟩ := exists_nat_ge ‖H (b z)‖
  have hz : z ∈ b ⁻¹' F n := hn
  have h₃ := h₁ n
  rw [he, h₂ n, indicator_of_mem hz, Function.comp_apply, hin _ _ hz] at h₃
  exact h₃.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
