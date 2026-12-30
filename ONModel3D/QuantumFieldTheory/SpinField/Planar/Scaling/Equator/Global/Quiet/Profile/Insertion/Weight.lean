module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Deposit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Price.Field
import Mathlib.Tactic.Ring

/-! The tilted law for every compactly supported source is an exact
longitudinal lattice tilt. The box needed here only depends on the
support and the sensor width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Critical MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)

variable {F : Frame} {f : Point 2 → ℝ} {D E : Finset Site}

def CoversField (F : Frame) (f : Point 2 → ℝ) (D : Finset Site) : Prop :=
  ∀ x, f x ≠ 0 → F.Covers x D

theorem CoversField.mono (h : F.CoversField f D) (he : D ⊆ E) : F.CoversField f E :=
  fun x hx z hz => he (h x hx z hz)

theorem covers_compact (F : Frame) (hf : HasCompactSupport f) :
    ∃ D, F.CoversField f D := by
  obtain ⟨R,hR⟩ := hf.isCompact.isBounded.exists_norm_le
  refine ⟨box ⌈(R + F.ρ + exp (-F.t)) * exp F.t⌉₊,fun x hx => covers_box ?_⟩
  exact (mul_le_mul_of_nonneg_right (add_le_add (add_le_add
    (hR x (subset_closure hx)) le_rfl) le_rfl) (exp_pos _).le).trans (Nat.le_ceil _)

theorem CoversField.site_support (h : F.CoversField f D) (hρ : 0 < F.ρ) :
    ∀ z ∉ D, F.site f z = 0 := by
  intro z hz
  exact site_eq_zero hρ fun x hx => Classical.byContradiction fun h₀ => hz (h x h₀ z hx)

theorem CoversField.field_eq (h : F.CoversField f D) (hρ : 0 < F.ρ) (hf : Integrable f)
    (σ : SpinConfiguration 2) : F.field f σ = ∑ z ∈ D, F.site f z * (σ z).val 0 := by
  let g (z : Site) (x : Point 2) := f x * F.fraction x z * ((σ z).val 0 / amp F.ν F.t)
  have hi (z : Site) (_ : z ∈ D) : Integrable (g z) := (site_integrable hρ hf z).mul_const _
  calc
    _ = ∫ x, ∑ z ∈ D, g z x := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : f x = 0
      · simp [g,hx]
      simp only [g,point_sum hρ (h x hx),Finset.mul_sum,mul_assoc]
    _ = _ := by
      rw [integral_finsetSum D hi]
      refine Finset.sum_congr rfl fun z _ => ?_
      unfold g site
      rw [integral_mul_const]
      ring

theorem CoversField.weight_eq (h : F.CoversField f D) (hρ : 0 < F.ρ) (hf : Integrable f) :
    F.weight f = Price.weight D (F.site f) := by
  funext σ
  simp only [weight,h.field_eq hρ hf,Price.weight,Gap.Screen.Positive.Exterior.signal,
    Pi.zero_apply,zero_mul,Finset.sum_const_zero,exp_zero,mul_one]
  rw [Finset.sum_coe_sort D (fun z => F.site f z * (σ z).val 0)]

theorem CoversField.weight_support (h : F.CoversField f D) (hρ : 0 < F.ρ) (hf : Integrable f) :
    DependsOn (F.weight f) (D : Set Site) := by
  rw [h.weight_eq hρ hf]
  exact Price.weight_support D (h.site_support hρ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
