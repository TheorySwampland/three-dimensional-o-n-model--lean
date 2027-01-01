module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The logarithmic direction is supported in a single annulus of
physical radii even as both the center and the flow time move. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}

variable {v K : ℝ}

structure Annular (r R B : ℝ) (f : Point 2 → ℝ) : Prop where
  price : ∀ y, |f y| ≤ B
  support : ∀ y, f y ≠ 0 → r ≤ ‖y‖ ∧ ‖y‖ ≤ R

theorem Annular.zero {r B : ℝ} {g : Point 2 → ℝ} (h : Annular r R B g)
    (hy : ‖y‖ < r) : g y = 0 :=
  Classical.byContradiction fun he => hy.not_ge (h.support y he).1

theorem Annular.remote {r B : ℝ} {g : Point 2 → ℝ} (h : Annular r R B g)
    (hx : R+1 < ‖x‖) (hy : ‖y-x‖ ≤ 1) : g y = 0 := by
  by_contra he
  have hh := norm_le_norm_add_norm_sub y x
  linarith only [hx,hy,hh,(h.support y he).2]

theorem annular_direction (H : WindowBound n) (hh : 0 < h)
    (hs : h ≤ H.δ/2) (hK : 0 < K) :
    ∃ r > (0:ℝ), ∃ R > (0:ℝ), ∃ B > (0:ℝ),
      ∀ {t s : ℝ} {x : Point 2} {v : ℝ}, Units t s x v K →
      Cap.window n (atPoint s x) ≠ 0 → Annular r R B (direction t s h x v) := by
  obtain ⟨A,hA,ha⟩ := tubeImage_bound H
  obtain ⟨Q⟩ := Diagonal.probe_bound H hh (by linarith only [hs,H.gap])
  have hp := Q.nonnegative
  refine ⟨(A*K)⁻¹,by positivity,K*A,by positivity,Q.B+1,by positivity,?_⟩
  intro t s x v hg hx
  refine ⟨fun y => (Q.bounded _ _).trans (le_add_of_nonneg_right zero_le_one),?_⟩
  intro y hy
  let q := atPoint s x
  let a := chartScale t s x
  let z := a⁻¹ • y
  let p := path q z (-v)
  have hi : Diagonal.probe h q p ≠ 0 := hy
  have hn : p ≠ 0 := fun he => hi (he.symm ▸ Q.fixed _ hx)
  have hd : 0 < denominator q z (-v) := by
    rcases (denominator_nonneg q z (-v)).eq_or_lt with he|he
    · exact (hn (by simp [p,path,← he])).elim
    exact he
  have hr : path q p v = z := by simpa only [neg_neg] using path_reverse hd
  obtain ⟨h₁,h₂⟩ := ha _ (probe_in_tube H hh hs hg.time hx hi)
  change ‖path q p v‖ ≤ A at h₁
  change ‖path q p v‖⁻¹ ≤ A at h₂
  have hz : path q p v ≠ 0 := tubeImage_ne (probe_in_tube H hh hs hg.time hx hi)
  rw [hr] at h₁ h₂ hz
  have hs' : 0 < a := chartScale_pos t hg.positive x
  have he : ‖y‖ = a*‖z‖ := by
    rw [show a*‖z‖ = ‖a • z‖ by rw [norm_smul a z,Real.norm_eq_abs,abs_of_pos hs']]
    unfold z
    rw [smul_inv_smul₀ hs'.ne']
  rw [he]
  constructor
  · rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < A*K)]
    have h₃ := (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hz)).mp h₂
    have h₄ := (inv_le_iff_one_le_mul₀ hs').mp hg.shell
    exact (one_le_mul_of_one_le_of_one_le h₃ h₄).trans_eq (by ring)
  exact mul_le_mul hg.chart h₁ (norm_nonneg _) hK.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
