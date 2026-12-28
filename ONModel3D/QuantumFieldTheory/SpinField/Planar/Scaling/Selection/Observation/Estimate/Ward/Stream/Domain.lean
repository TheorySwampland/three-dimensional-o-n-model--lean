module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Root.Region

/-! # All roots outside the selected cells see a rigid velocity -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (blur blur_sub)
open Discrete.Cover (Layout Plateau box_le wordRadius pairRadius Sizes)
open Construction.Displacement (origin_mem)
open Ward.Blur (triple triple_eq triple_sum triple_curl)

variable {n m M r H R : ℕ} {x : Fin n → Site} {a : Spacing} {h : ℝ}
    {y z : Site}
open QFTInfra.Foundation
open Detector (point)
open Discrete (diff)
open Discrete.Common
open Construction.Response
open scoped Topology ContDiff

variable {F : Difference.Tensor}

open Discrete.Cover.Interpolation (point_sub point_norm)

variable {w : ℝ}

open Source.Local.Report.External (Region)
open Discrete.Cover.Interpolation (outer)

def Padded (a : Spacing) (M : ℕ) (F : Difference.Tensor) :=
  ∀ i j, ∀ y ∉ box (3*M/4), physical a F i j y = 0

theorem Padded.zero (hf : Padded a M F) (hM : 128 ≤ M)
    (i j : Fin 3) (p : Point 2) (hp : a.val * M ≤ ‖p‖) : extend a M F i j p = 0 := by
  refine (outer a hM (hf i j) p (le_trans (mul_le_mul_of_nonneg_left ?_ a.property.le)
    hp)).eq_of_nhds
  linarith only [Nat.cast_nonneg (α := ℝ) M]

theorem Padded.field_zero (hf : Padded a M F) (hM : 128 ≤ M)
    (p : Point 2) (hp : a.val * (7*M/8:ℝ) ≤ ‖p‖) : field a M F p = 0 := by
  have he (i j : Fin 3) : fderiv ℝ (extend a M F i j) p = 0 := by
    have hv : ⇑(extend a M F i j) =ᶠ[𝓝 p] fun _ => 0 := outer a hM (hf i j) p hp
    rw [hv.fderiv_eq,fderiv_const_apply]
  funext i
  change Stokes.velocity (extend a M F) i p = 0
  simp only [Stokes.velocity_apply,he,zero_apply,sub_self,
    Finset.sum_const_zero]

theorem Padded.exterior (hf : Padded a M F) (hM : 128 ≤ M)
    (hw : 128*w ≤ a.val * M) (hy : y ∉ box M) :
    Flux.Flat (field a M F) (point a y) (2*w) 0 := by
  intro p hp
  have hb := norm_le_norm_sub_add (point a y) p
  rw [norm_sub_rev,point_norm] at hb
  rw [mem_box_norm,not_le] at hy
  have hh : a.val * (7*M/8:ℝ) < ‖p‖ := by
    linarith only [mul_lt_mul_of_pos_left hy a.property,hw,hp,hb,
      mul_nonneg a.property.le (Nat.cast_nonneg (α := ℝ) M)]
  filter_upwards [continuous_norm.continuousAt.eventually_const_le hh] with q hq
  exact hf.field_zero hM q hq

theorem body (p : Layout m H M x) (hh : 32*m ≤ H) (hw : 128*w ≤ a.val*m)
    (ha : ∀ i, Affine a (H/2) (x i) F) (i : Fin n) :
    Flux.Flat (field a M F) (point a (x i)) (2*w+a.val*(2*m)) (point a (x i)) := by
  have hu : (16:ℝ) * m ≤ ((H/2:ℕ):ℝ) := by
    exact_mod_cast (show 16*m ≤ H/2 by omega)
  have h := (ha i).flat (p.center i) (by have := p.outer; omega)
    (by have := p.positive; omega)
  intro t ht
  exact h t (ht.trans (by
    linarith only [hw,mul_le_mul_of_nonneg_left hu a.property.le,
      mul_nonneg a.property.le (Nat.cast_nonneg (α := ℝ) m)]))

theorem region {N : ℕ} (p : Layout m H M x) (hh : 32*m ≤ H)
    (hw : 128*w ≤ (mesh N).val*m) (hw₀ : 0 ≤ w)
    (ha : ∀ i, Affine (mesh N) (H/2) (x i) F) (hf : Padded (mesh N) M F) :
    Region (extend (mesh N) M F) (point (mesh N) ∘ x) (point (mesh N) ∘ x) N w
      (active M m x) := by
  have ht := body p hh hw ha
  have hn := p.outer
  have hm := p.positive
  refine ⟨?_,fun y hy i => active_far (mesh N) hw hy i,?_⟩
  · intro i t hu
    exact ht i t (hu.trans (by
      linarith only [hw₀,mul_nonneg (mesh N).property.le (Nat.cast_nonneg (α := ℝ) m)]))
  intro y hy
  by_cases hc : y ∈ box M
  · have h : ¬ ∀ i, y-x i ∉ box (2*m) := fun e => hy (Finset.mem_filter.mpr ⟨hc,e⟩)
    push Not at h
    obtain ⟨i,hi⟩ := h
    refine ⟨point (mesh N) (x i),fun t hu => ht i t ?_⟩
    refine (norm_sub_le_norm_sub_add_norm_sub _ (point (mesh N) y) _).trans (add_le_add hu ?_)
    rw [point_sub]
    have hi' := mem_box_norm.mp hi
    rw [Nat.cast_mul,Nat.cast_ofNat] at hi'
    exact mul_le_mul_of_nonneg_left hi' (mesh N).property.le
  exact ⟨0,hf.exterior (by omega) (hw.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : m ≤ M))
      (mesh N).property.le)) hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream
end
