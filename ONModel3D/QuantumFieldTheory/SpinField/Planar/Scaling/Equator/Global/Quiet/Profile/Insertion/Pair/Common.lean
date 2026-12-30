module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Enlarge the two small holes to one common ball. Relative to
that large hole the added source is nonnegative and avoids both
prediction guards, including the sensor and mesh allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open MeasureTheory Real Stress.Fixed
open QFTInfra.Foundation (Point)
open Price (Hole)

variable {F : Frame} {u v B : ℝ} {f : Point 2 → ℝ} {x z : Site} {p q : Hole}

def between (F : Frame) (u v : ℝ) (x z : Site) (f : Point 2 → ℝ) :=
  F.blank u z (F.band u v x f)

theorem between_eq (hu : 0 < u) (ha : 8*u ≤ dist (F.position x) (F.position z))
    (hc : dist (F.position x) (F.position z) + 4*u ≤ v) (f : Point 2 → ℝ) :
    F.between u v x z f =
      F.removed v x f - F.removed u x f - F.removed u z f := by
  have hv : 0 < v := by linarith only [hu,ha,hc]
  rw [between,blank,band,blank,blank,sub_sub_sub_cancel_left]
  congr 1
  funext y
  rw [removed,removed]
  by_cases h : 4*u ≤ ‖y - F.position z‖
  · rw [cut_zero hu h,mul_zero,mul_zero]
  rw [← dist_eq_norm] at h
  have hh := dist_triangle (F.position x) y (F.position z)
  rw [dist_comm (F.position x) y] at hh
  have he := dist_triangle y (F.position z) (F.position x)
  rw [dist_comm (F.position z) (F.position x)] at he
  have h₁ : 4*u ≤ ‖y - F.position x‖ := by
    rw [← dist_eq_norm]
    linarith only [ha,h,hh]
  have h₂ : ‖y - F.position x‖ ≤ v := by
    rw [← dist_eq_norm]
    linarith only [hc,h,he]
  rw [Pi.sub_apply,removed,removed,cut_one hv h₂,cut_zero hu h₁,mul_one,mul_zero,sub_zero]

theorem between_mask (hρ : 0 < F.ρ) (hu : 0 < u)
    (ha : 8*u ≤ dist (F.position x) (F.position z))
    (hc : dist (F.position x) (F.position z) + 4*u ≤ v)
    (hf : CompactSource f) (X Y : Observable) :
    F.mask u x f X * F.mask u z f Y - F.mask v x f (X*Y) =
      F.mask v x f (X*Y * (F.weight (F.between u v x z f) - 1)) := by
  have h₀ := hf.removed F v x
  have h₁ := hf.removed F u x
  have h₂ := hf.removed F u z
  have hn (g : Point 2 → ℝ) (σ) : F.field (-g) σ = -F.field g σ := by
    simp only [field,Pi.neg_apply,neg_mul,integral_neg]
  funext σ
  have he : F.weight (F.between u v x z f) σ * F.weight (-F.removed v x f) σ =
      F.weight (-F.removed u x f) σ * F.weight (-F.removed u z f) σ := by
    simp only [weight,hn,between_eq hu ha hc,field_sub hρ (h₀.integrable.sub h₁.integrable)
      h₂.integrable,field_sub hρ h₀.integrable h₁.integrable,Pi.sub_apply,← exp_add]
    congr 1
    ring
  simp only [mask,Pi.sub_apply,Pi.mul_apply,Pi.one_apply]
  linear_combination -(X σ * Y σ) * he

theorem Fits.between_cover (hp : F.Fits p u) (hq : F.Fits q u)
    (hu : 0 < u) (hv : u ≤ v) (f : Point 2 → ℝ) :
    F.CoversField (F.between u v p.x q.x f)
      (F.region p.x v \ (p.guard ∪ q.guard)) := by
  intro y hy w hw
  have h₀ : F.band u v p.x f y ≠ 0 := by
    intro h
    exact hy (by rw [between,blank,Pi.sub_apply,removed,h,zero_mul,sub_zero])
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp (hp.band_covers hu hv f y h₀ w hw)
  refine Finset.mem_sdiff.mpr ⟨h₁,fun hm => ?_⟩
  have h₃ := (Finset.mem_union.mp hm).resolve_left h₂
  have he : ‖y - F.position q.x‖ ≤ u := by
    rw [← dist_eq_norm]
    rw [dist_comm] at hw
    refine (dist_triangle _ (F.position w) _).trans ?_
    linarith only [hw,hq.close h₃]
  exact hy (by rw [between,blank,Pi.sub_apply,removed,cut_one hu he,mul_one,sub_self])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
