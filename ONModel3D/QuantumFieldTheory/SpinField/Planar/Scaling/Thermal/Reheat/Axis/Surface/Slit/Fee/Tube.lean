module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit.Fee.Cap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The infinite row controls all rounded records in one fixed box.
Passing through the finite-volume limit gives the two remote readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit

open MeasureTheory Filter StatisticalMechanics
open UniqueCFT.Entropy.Sweep
open Equator.Plane (place)
open Equator.Prior (flat)
open Equator.Arm.Opening.Guard (spot Flat mem_box flat_mem flat_flat lift spot_place spot_le bounded)
open Equator.Loop.Time.Lower.Slit (Curve Column prior prior_iff window_prior column_mono column_norm)
open scoped Classical Topology

theorem tube {rows : ℕ → Length.Band}
    {f : Curve} {U : Ultrafilter ℕ} {R : ℕ → ℝ} (hR : Tendsto R U atTop)
    (h : Caps rows f U R) : Tube rows f U R := by
  intro a s δ ha hu hs hδ
  obtain ⟨w,hw,h⟩ := h a (s/2) (δ/2) ha hu (half_pos hs) (half_pos hδ)
  let u := min w (1/2)
  have hu₀ : 0 < u := lt_min hw (by norm_num)
  have huw : u ≤ w := min_le_left ..
  refine ⟨u,hu₀,?_⟩
  filter_upwards [h,hR.eventually_ge_atTop 1] with i hi hr₁
  intro ω hω
  let r := R i
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  let m := ⌈8*r⌉₊
  have hm : 8*r ≤ (m:ℝ) := Nat.le_ceil _
  filter_upwards [Guard.window_bound (rows i) (box m) (half_pos hδ)] with n hn
  intro e he hew C D _ _ hc hd hfar
  let J := flat (sites ω (prior f r a e))
  let P := flat C
  let Q := flat D
  have hJ : Flat J := flat_flat _
  have hP : Flat P := flat_flat _
  have hQ : Flat Q := flat_flat _
  have hj {x : Site} (hx : x ∈ J) : spot ω x ∈ prior f r a e := by
    obtain ⟨j,hj,rfl⟩ := flat_mem.mp hx
    rw [spot_place]
    exact (mem_sites (window_prior f r a e).bounded).mp hj
  have hJbox : J ⊆ box m := by
    intro x hx
    apply mem_box.mpr
    have hb := bounded hω (hJ x hx) (prior_iff.mp (hj hx)).1.le
    change 1 ≤ r at hr₁
    linarith only [hb,hr₁,hm]
  have hc' {x : Site} (hx : x ∈ P) : spot ω x ∈ Column f u r := by
    obtain ⟨j,hj,rfl⟩ := flat_mem.mp hx
    rw [spot_place]
    exact hc j hj
  have hPbox : P ⊆ box m := by
    intro x hx
    apply mem_box.mpr
    have hb := bounded hω (hP x hx) (column_norm f hr.le (min_le_right ..) (hc' hx))
    change 1 ≤ r at hr₁
    linarith only [hb,hr₁,hm]
  have hQbound (x : Site) (hx : x ∈ Q) : ‖x‖ ≤ 8*r := by
    obtain ⟨j,hj,rfl⟩ := flat_mem.mp hx
    have hb : ‖spot ω (place j)‖ ≤ 5*r := by rw [spot_place]; exact hd j hj
    have h := bounded hω rfl hb
    change 1 ≤ r at hr₁
    linarith only [h,hr₁]
  have hQbox : Q ⊆ box m := fun x hx => mem_box.mpr ((hQbound x hx).trans hm)
  have hNear (x : Site) (hx : x 0 = 0) (hz : spot ω x ∈ prior f r a e) : x ∈ J :=
    flat_mem.mpr ⟨![x 1,x 2],(mem_sites (window_prior f r a e).bounded).mpr hz,lift hx⟩
  have hDist (x : Site) (hx : x ∈ P) (y : Site) (hy : y ∈ Q) : s/2*r ≤ ‖x-y‖ := by
    obtain ⟨j,hj,rfl⟩ := flat_mem.mp hx
    obtain ⟨k,hk,rfl⟩ := flat_mem.mp hy
    have h := spot_le ω (place j) (place k)
    rw [spot_place,spot_place] at h
    have hf := hfar j hj k hk
    change s*r ≤ ‖position ω j - position ω k‖ at hf
    linarith only [h,hf]
  have hcmi := hi ω hω e he (hew.trans huw) J P Q hJ hP hQ hQbound (fun _ hx => hj hx)
    (fun _ hx => column_mono f hr.le huw (hc' hx)) (fun x hx _ _ _ => hNear x hx) hDist
  have hvolume := hn J hJbox P hPbox Q hQbox
  exact hvolume.trans (by linarith only [hcmi])

theorem narrow_of_thin {rows : ℕ → Length.Band} {f : Curve} {U : Ultrafilter ℕ} {R : ℕ → ℝ}
    (hc : Guard.Corner) (hd : Guard.Dense) (hb : Sheet.Block) (hm : Sheet.Moment) (ha : Small)
    (hR : Tendsto R U atTop) (hz : Tendsto (fun i => R i * Thermal.m (rows i)) U (𝓝 0))
    (ht : Thin rows f U R) : Narrow rows f U R :=
  narrow hR hz (island f hb hd hm ha) (tube hR (caps hc hR hz ht (complete f hb hd)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slit
end
