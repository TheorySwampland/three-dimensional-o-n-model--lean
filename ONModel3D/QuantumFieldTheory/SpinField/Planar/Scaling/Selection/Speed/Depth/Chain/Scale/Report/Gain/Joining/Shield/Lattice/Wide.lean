module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Outer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quarter of the original path length still gives exponential
decay and covers every inner radius up to eight ninths of the
outer radius. This allows a spherical test inside a cubic chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset
open March (Band Zone)
open Shield.Tree (Balls shrink)
open Frontier (Layout)
open scoped Classical

variable {T : Type} {R r u v : ℝ} {k h m : ℕ} {L : Layout T} {B : Balls T Space}

def wideLength (v r : ℝ) := lengthOf (v/4) r

theorem wide_rate (hv : 0 ≤ v) (hr : 0 < r) :
    1/(512*r)*v ≤ (wideLength v r:ℝ) + 1 ∧ 512*(wideLength v r:ℝ)*r ≤ v := by
  obtain ⟨h₁,h₂⟩ := width_rate (show 0 ≤ v/4 by positivity) hr
  unfold wideLength
  have he : 1/(512*r)*v = 1/(128*r)*(v/4) := by
    field_simp
    ring
  exact ⟨he.trans_le h₁,by linarith only [h₂]⟩

theorem wide_horizon (hv : 0 ≤ v) (hr : 0 < r) {a t : ℝ}
    (ha : 1024 ≤ a) (ht : t ≤ 2*v) : t ≤ a * (((wideLength v r+1:ℕ):ℝ)*r) := by
  have h := (wide_rate hv hr).1
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)] at h
  rw [Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
  linarith only [ht,h]

theorem wide_band [Fintype T] (G : Mesh T R k) (hk : 0 < k)
    (use : T → Prop) (z : Space)
    (hL : ∀ i j, L.apart i j ↔ G.apart i j)
    (hs : ∀ i, use i → G.side i ≤ 1)
    (hm : 0 < m) (hu : 9*u ≤ 8*v) (hv : 512*span R k m ≤ v) :
    ∃ n, Band (outer G.balls use z v (span R k m)) L m n (wideLength v (span R k m))
      v (span R k m) (u+2*span R k m) := by
  let t := span R k m
  have hr : 0 < t := zero_lt_one.trans_le (span_large G.large hk _)
  have hR : 0 ≤ v := (by positivity : 0 ≤ 512*t).trans hv
  obtain ⟨n,hn⟩ := bottom G.balls t
  refine ⟨n,⟨?_,?_,?_⟩,hr,hm,hn,G.spacing hL _⟩
  · intro i hi
    exact (le_div_iff₀ (by positivity : 0 < (256:ℝ)^(m+1))).mpr
      ((G.span_le m i).trans (mul_le_of_le_one_right hr.le (hs i hi)))
  · change v-2*t + shrink t (m+1) ≤ v
    linarith only [Tree.shrink_le hr (m+1),hr]
  change 512*t ≤ v at hv
  change u+2*t+2*shrink t (m+1)+(16*(wideLength v t:ℝ)+4)*t ≤ v-2*t
  linarith only [hu,hv,hr,Tree.shrink_le hr (m+1),(wide_rate hR hr).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
