module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Active
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail.Region
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Region

/-! The same pair of lattice cutoffs works for the entire test word
and every retained reference pair at a given mesh. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical Filter
open Contact (width)
open Tail (points nodes scale)
open Speed (spacing error)

variable {ξ σ h : ℝ}

theorem eventually_sizes (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ)
    (hh : 0 < h) (hu : h ≤ 1) :
    ∀ᶠ t : ℝ in atTop,
      Sizes (spacing t) (error ξ t ^ σ) h (width ξ (2*σ) t) := by
  have hs := Contact.tendsto_power hξ hσ
  have hp : 0 < 2*σ := by positivity
  filter_upwards [hs.eventually_lt_const (by norm_num : (0:ℝ) < 1/256),
    hs.eventually_lt_const hh,(Contact.tendsto_width hξ hξ₁ hp).eventually_ge_atTop 8,
    Contact.physical_width hξ hξ₁ hp] with t h₁ h₂ h₃ h₄
  have he : error ξ t ^ (2*σ) = (error ξ t ^ σ)^2 := by
    rw [two_mul,Real.rpow_add (Speed.error_pos ξ t),sq]
  rw [he] at h₄
  exact ⟨Real.rpow_pos_of_pos (Speed.error_pos ξ t) _,h₁.le,h₂.le,hu,h₃,h₄.1,h₄.2⟩

theorem eventually_pairs (ν : Law) (p : RealTest)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ nodes ν (spacing t) (scale ξ σ t) p (width ξ σ t),
      let a := spacing t
      let s := error ξ t ^ σ
      s/4 < a.val * dist (x 1) (x 0) ∧ ∀ i, a.val * ‖x i‖ < 3/s := by
  filter_upwards [Tail.physical_nodes ν p hξ hξ₁ hσ] with t hu x hx
  simpa only [jointPoint,dist_sample_site,norm_sample_site] using hu x hx

theorem FixedRadius.layout {ν : Law} {i : Separate.Test} (hi : FixedRadius ν i h)
    (p : RealTest) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) (hh : 0 < h) (hu : h ≤ 1) :
    ∀ᶠ t : ℝ in atTop,
      let a := spacing t
      let s := error ξ t ^ σ
      let m := width ξ (2*σ) t
      let M := horizon a s
      Sizes a s h m ∧
        (∀ x ∈ points ν a i, Layout m (wordRadius a h) M x) ∧
        (∀ x ∈ nodes ν a (scale ξ σ t) p (width ξ σ t), Layout m (pairRadius a h x) M x) := by
  filter_upwards [eventually_sizes hξ hξ₁ hσ hh hu,eventually_pairs ν p hξ hξ₁ hσ]
    with t ht hx
  exact ⟨ht,ht.points hi,fun x h => ht.pair (hx x h).2 (hx x h).1⟩

theorem eventually_layout (ν : Law) (p : RealTest) (i : Separate.Test)
    (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hσ : 0 < σ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ ∀ᶠ t : ℝ in atTop,
      let a := spacing t
      let s := error ξ t ^ σ
      let m := width ξ (2*σ) t
      let M := horizon a s
      Sizes a s h m ∧
        (∀ x ∈ points ν a i, Layout m (wordRadius a h) M x) ∧
        (∀ x ∈ nodes ν a (scale ξ σ t) p (width ξ σ t), Layout m (pairRadius a h x) M x) := by
  obtain ⟨h,hh,hu,hi⟩ := fixed_radius ν i
  exact ⟨h,hh,hu,hi.layout p hξ hξ₁ hσ hh hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
