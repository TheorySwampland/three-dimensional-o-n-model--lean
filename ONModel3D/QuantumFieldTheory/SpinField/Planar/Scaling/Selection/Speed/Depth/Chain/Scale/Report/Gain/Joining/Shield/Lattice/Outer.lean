module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Folder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.March.Record
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choose the initial path spacing before either radius of the
annulus. The inner radius may be as large as two thirds of the
outer one. The ledger horizon can cover its whole diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset Filter
open March (Band Zone)
open Shield.Tree (Balls shrink)
open Frontier (Layout)
open scoped Classical

variable {T : Type} {R r u v : ℝ} {k h m : ℕ} {L : Layout T} {B : Balls T Space}

def span (R : ℝ) (k m : ℕ) := 3*(k:ℝ)*(5000*R)*256^(m+1)

theorem span_large (hr : 1 ≤ R) (hk : 0 < k) (m : ℕ) : 1 ≤ span R k m := by
  have ht : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr hk
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (show 1 ≤ 3*(k:ℝ) by linarith only [ht])
      (show 1 ≤ 5000*R by linarith only [hr]))
    (one_le_pow₀ (by norm_num))

theorem Mesh.span_le (G : Mesh T R k) (m : ℕ) (i : T) :
    G.balls.radius i * 256^(m+1) ≤ span R k m * G.side i := by
  refine (mul_le_mul_of_nonneg_right (G.upper i) (by positivity)).trans_eq ?_
  unfold span unit
  ring

theorem bottom [Fintype T] (B : Balls T Space) (r : ℝ) :
    ∃ n : ℕ, ∀ i, shrink r (n+1) < B.radius i := by
  have ht : Tendsto (fun n : ℕ => (256:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  suffices ∀ᶠ n : ℕ in atTop, ∀ i, shrink r (n+1) < B.radius i from this.exists
  refine eventually_all.mpr fun i => ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (r/B.radius i))] with n hn
  exact (div_lt_iff₀ (by positivity : 0 < (256:ℝ)^(n+1))).mpr
    ((div_lt_iff₀' (B.positive i)).mp (hn.trans_le
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (256:ℝ)) (Nat.le_succ _))))

def lengthOf (v r : ℝ) := ⌊v/(128*r)⌋₊

theorem width_rate (hv : 0 ≤ v) (hr : 0 < r) :
    1/(128*r)*v ≤ (lengthOf v r:ℝ) + 1 ∧ 128*(lengthOf v r:ℝ)*r ≤ v := by
  constructor
  · rw [one_div,inv_mul_eq_div]
    exact (Nat.lt_floor_add_one _).le
  rw [mul_comm (128:ℝ),mul_assoc]
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem horizon (hv : 0 ≤ v) (hr : 0 < r) {a t : ℝ}
    (ha : 256 ≤ a) (ht : t ≤ 2*v) : t ≤ a * (((lengthOf v r+1:ℕ):ℝ)*r) := by
  have h := (width_rate hv hr).1
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity)] at h
  rw [Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
  linarith only [ht,h]

def outer (B : Balls T Space) (use : T → Prop) (z : Space) (v r : ℝ) : Zone B :=
  ⟨use,z,v-2*r⟩

theorem outer_band [Fintype T] (G : Mesh T R k) (hk : 0 < k)
    (use : T → Prop) (z : Space)
    (hL : ∀ i j, L.apart i j ↔ G.apart i j)
    (hs : ∀ i, use i → G.side i ≤ 1)
    (hm : 0 < m) (hu : 3*u ≤ 2*v) (hv : 128*span R k m ≤ v) :
    ∃ n, Band (outer G.balls use z v (span R k m)) L m n (lengthOf v (span R k m))
      v (span R k m) (u+2*span R k m) := by
  let t := span R k m
  have hr : 0 < t := zero_lt_one.trans_le (span_large G.large hk _)
  have hR : 0 ≤ v := (by positivity : 0 ≤ 128*t).trans hv
  obtain ⟨n,hn⟩ := bottom G.balls t
  refine ⟨n,⟨?_,?_,?_⟩,hr,hm,hn,G.spacing hL _⟩
  · intro i hi
    exact (le_div_iff₀ (by positivity : 0 < (256:ℝ)^(m+1))).mpr
      ((G.span_le m i).trans (mul_le_of_le_one_right hr.le (hs i hi)))
  · change v-2*t + shrink t (m+1) ≤ v
    linarith only [Tree.shrink_le hr (m+1),hr]
  change 128*t ≤ v at hv
  change u+2*t+2*shrink t (m+1)+(16*(lengthOf v t:ℝ)+4)*t ≤ v-2*t
  linarith only [hu,hv,hr,Tree.shrink_le hr (m+1),(width_rate hR hr).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
