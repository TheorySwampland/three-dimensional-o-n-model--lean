module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Domain

/-! # Prescribed velocities on the inactive cells

Interpolation recovers the three slopes throughout a neighborhood of
each marked site. Off the large box the padded extension is zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical QFTInfra.Foundation
open Selection.Observation.Estimate
open Discrete.Common
open Discrete.Cover (Layout box_le)
open Ward Ward.Stream
open Stress.Fixed.Construction
open Detector (point)
open Trace.Difference (Tensor)

variable {n m M H : ℕ} {x : Fin n → Site} {a : Spacing}
    {z : Site} {v : Point 2} {F : Tensor}
open Filter
open Trace.Source.Local.Report.External (Region)
open Discrete.Cover.Interpolation (point_sub)
open Response
open scoped Topology ContDiff

theorem Affine.velocity (hf : Affine H z v F) (hz : z ∈ box (M/4))
    (ho : 8*H ≤ M) (hH : 16 ≤ H) {p : Point 2} (hp : ‖p-point a z‖ ≤ a.val * H / 2) :
    field a M F p = v := by
  have he (i j k : Fin 3) :
      fderiv ℝ (Stream.extend a M F i j) p (Pi.single k 1) = slope v i j k := by
    obtain ⟨b,hb⟩ := hf.physical_eq a i j
    exact Discrete.Cover.Interpolation.affine hz ho hH hb hp k
  funext i
  change Stokes.velocity (Stream.extend a M F) i p = _
  rw [Stokes.velocity_apply]
  simp only [he,slope_curl]

theorem Affine.flat (hf : Affine H z v F) (hz : z ∈ box (M/4))
    (ho : 8*H ≤ M) (hH : 16 ≤ H) :
    Flux.Flat (field a M F) (point a z) (a.val * H / 4) v := by
  intro p hp
  have ha : 0 < a.val := a.property
  have hH' : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
  have hh : ‖p-point a z‖ < a.val * H / 2 :=
    hp.trans_lt (by linarith only [mul_pos ha hH'])
  have hc : Continuous (fun q => ‖q-point a z‖) := by fun_prop
  filter_upwards [hc.continuousAt.eventually_le_const hh] with q hq
  exact hf.velocity hz ho hH hq

variable {w : ℝ} {v : Fin n → Point 2}

theorem body (p : Layout m H M x) (hh : 32*m ≤ H) (hw : 128*w ≤ a.val*m)
    (ha : ∀ i, Affine (H/2) (x i) (v i) F) (i : Fin n) :
    Flux.Flat (field a M F) (point a (x i)) (2*w+a.val*(2*m)) (v i) := by
  have hu : (16:ℝ) * m ≤ ((H/2:ℕ):ℝ) := by
    exact_mod_cast (show 16*m ≤ H/2 by omega)
  have h := (ha i).flat (a := a) (p.center i) (by have := p.outer; omega)
    (by have := p.positive; omega)
  intro t ht
  exact h t (ht.trans (by
    linarith only [hw,mul_le_mul_of_nonneg_left hu a.property.le,
      mul_nonneg a.property.le (Nat.cast_nonneg (α := ℝ) m)]))

theorem region {N : ℕ} (p : Layout m H M x) (hh : 32*m ≤ H)
    (hw : 128*w ≤ (mesh N).val*m) (hw₀ : 0 ≤ w)
    (ha : ∀ i, Affine (H/2) (x i) (v i) F) (hf : Padded (mesh N) M F) :
    Region (Stream.extend (mesh N) M F) (point (mesh N) ∘ x) v N w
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
    refine ⟨v i,fun t hu => ht i t ?_⟩
    refine (norm_sub_le_norm_sub_add_norm_sub _ (point (mesh N) y) _).trans (add_le_add hu ?_)
    rw [point_sub]
    have hi' := mem_box_norm.mp hi
    rw [Nat.cast_mul,Nat.cast_ofNat] at hi'
    exact mul_le_mul_of_nonneg_left hi' (mesh N).property.le
  exact ⟨0,hf.exterior (by omega) (hw.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : m ≤ M))
      (mesh N).property.le)) hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
