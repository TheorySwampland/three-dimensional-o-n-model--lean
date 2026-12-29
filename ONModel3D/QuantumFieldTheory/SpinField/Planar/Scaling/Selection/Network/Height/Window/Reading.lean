module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bounded magnetic readings of a region which pass to the limit in
every coupling of the fields. They include the bounded continuous
functions of finitely many compact windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window

open Critical MeasureTheory Filter QFTInfra.Foundation
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Strong.Magnetic (info info_le)
open scoped Topology

/-- Convergence of all field values in measure gives convergence of
the reading in mean square. -/
def Converges (X : Field 2 → ℝ) : Prop :=
  ∀ (Ξ : Type) [MeasurableSpace Ξ] (ρ : Measure Ξ) [IsProbabilityMeasure ρ]
    (F : ℕ → Ξ → Field 2) (G : Ξ → Field 2), (∀ n, Measurable (F n)) → Measurable G →
    (∀ f : SpinTest 2, TendstoInMeasure ρ (fun n ξ => F n ξ f) atTop (fun ξ => G ξ f)) →
    Tendsto (fun n => ∫ ξ, (X (F n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0)

theorem square_integrable {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {X : Field 2 → ℝ} (hX : Measurable X) (hb : ∃ C : ℝ, ∀ ω, |X ω| ≤ C)
    {F G : Ξ → Field 2} (hF : Measurable F) (hG : Measurable G) :
    Integrable (fun ξ => (X (F ξ) - X (G ξ))^2) ρ := by
  obtain ⟨C,hC⟩ := hb
  refine Integrable.of_bound
    (((hX.comp hF).sub (hX.comp hG)).pow_const 2).aestronglyMeasurable ((C+C)^2)
    (.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hC _) (hC _))) 2

private theorem converges_add {X Y : Field 2 → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hb : ∃ C : ℝ, ∀ ω, |X ω| ≤ C) (hb' : ∃ C : ℝ, ∀ ω, |Y ω| ≤ C)
    (hc : Converges X) (hc' : Converges Y) : Converges (X + Y) := by
  intro Ξ _ ρ _ F G hF hG h
  have ht := ((hc Ξ ρ F G hF hG h).const_mul 2).add ((hc' Ξ ρ F G hF hG h).const_mul 2)
  simp only [mul_zero,add_zero] at ht
  refine squeeze_zero (fun n => integral_nonneg fun ξ => sq_nonneg _) (fun n => ?_) ht
  have h₁ := (square_integrable (ρ := ρ) hX hb (hF n) hG).const_mul 2
  have h₂ := (square_integrable (ρ := ρ) hY hb' (hF n) hG).const_mul 2
  rw [← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂]
  refine integral_mono (square_integrable (hX.add hY) ?_ (hF n) hG) (h₁.add h₂) fun ξ => ?_
  · obtain ⟨C,hC⟩ := hb
    obtain ⟨D,hD⟩ := hb'
    exact ⟨C+D,fun ω => (abs_add_le _ _).trans (add_le_add (hC ω) (hD ω))⟩
  · simp only [Pi.add_apply]
    nlinarith only [sq_nonneg ((X (F n ξ) - X (G ξ)) - (Y (F n ξ) - Y (G ξ)))]

/-- The admissible templates of a region form a real vector space. -/
def readings (V : Set (Point 2)) : Submodule ℝ (Field 2 → ℝ) where
  carrier := {X | Measurable[info V] X ∧ (∃ C : ℝ, ∀ ω, |X ω| ≤ C) ∧ Converges X}
  zero_mem' := ⟨measurable_const,⟨0,fun _ => abs_zero.le⟩,fun Ξ _ ρ _ F G _ _ _ => by
    simp only [Pi.zero_apply,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      integral_zero,tendsto_const_nhds]⟩
  add_mem' := by
    rintro X Y ⟨hX,hb,hc⟩ ⟨hY,hb',hc'⟩
    refine ⟨hX.add hY,?_,converges_add (hX.mono (info_le V) le_rfl)
      (hY.mono (info_le V) le_rfl) hb hb' hc hc'⟩
    obtain ⟨C,hC⟩ := hb
    obtain ⟨D,hD⟩ := hb'
    exact ⟨C+D,fun ω => (abs_add_le _ _).trans (add_le_add (hC ω) (hD ω))⟩
  smul_mem' := by
    rintro c X ⟨hX,⟨C,hC⟩,hc⟩
    refine ⟨hX.const_mul c,⟨|c| * C,fun ω => ?_⟩,fun Ξ _ ρ _ F G hF hG h => ?_⟩
    · rw [Pi.smul_apply,smul_eq_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg c)
    · have ht := (hc Ξ ρ F G hF hG h).const_mul (c^2)
      rw [mul_zero] at ht
      refine ht.congr fun n => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ξ => ?_)
      simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,mul_pow]

variable {V V' : Set (Point 2)} {X : Field 2 → ℝ}

theorem cylinder_mem (h : Cylinder V X) : X ∈ readings V := by
  obtain ⟨C,_,hC⟩ := h.bounded
  exact ⟨h.measurable,⟨C,hC⟩,fun _ _ _ _ _ _ hF hG ht => h.converges hF hG ht⟩

theorem measurable (X : readings V) : Measurable X.val := X.property.1.mono (info_le V) le_rfl

theorem memLp (X : readings V) {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ) [IsFiniteMeasure ρ]
    {F : Ξ → Field 2} (hF : Measurable F) : MemLp (X.val ∘ F) 2 ρ := by
  obtain ⟨C,hC⟩ := X.property.2.1
  exact MemLp.of_bound ((measurable X).comp hF).aestronglyMeasurable C (.of_forall fun _ => hC _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window
end
