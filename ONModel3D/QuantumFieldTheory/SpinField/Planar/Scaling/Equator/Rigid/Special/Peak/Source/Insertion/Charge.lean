module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Source
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The contact point stays at the lattice site while the
normalization and source strength both vary. Their product has
one scalar coefficient in the prescribed direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile (codim)

theorem Tangent.scaled {A : Observable} (hA : IsBoundedObservable A) {f g : ℝ → ℝ}
    (h : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) :
    Tangent (fun t => f t • A) (fun t => g t • A) := by
  have hf := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  refine ⟨fun _ => measurable_const.mul hA.1, fun _ => measurable_const.mul hA.1,
    fun t σ => (h t).mul_const (A σ), ?_⟩
  obtain ⟨B, hb⟩ := hA.2
  obtain ⟨C, hc⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hf.abs.add hg.abs).continuousOn
  refine ⟨|C| * |B|, by positivity, fun t ht σ => ?_⟩
  have hu : ‖|f t| + |g t|‖ ≤ C := hc t ht
  rw [Real.norm_of_nonneg (by positivity)] at hu
  have hd := hu.trans (le_abs_self C)
  have hx := (hb σ).trans (le_abs_self B)
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact ⟨mul_le_mul ((le_add_of_nonneg_right (abs_nonneg _)).trans hd) hx
    (abs_nonneg _) (abs_nonneg _), mul_le_mul ((le_add_of_nonneg_left (abs_nonneg _)).trans hd)
      hx (abs_nonneg _) (abs_nonneg _)⟩

def charge (F : Frame) (u : ℝ) (z : Site) (f ω : Point 2 → ℝ) :=
  drift F.ν (F.t + ω (F.position z)) * f (F.position z) +
    F.correction u z ω * drive F f ω (F.position z)

variable {F : Frame}

theorem correction_at (hν : IsFreeBoundaryState betaChi F.ν)
    (u : ℝ) (z : Site) (ω b : Point 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => F.correction u z (ω + r • b))
      (drift F.ν (F.t + (ω + t • b) (F.position z)) * b (F.position z)) t := by
  have h := codim_hasDerivAt hν (F.t + (ω (F.position z) + t * b (F.position z)))
  have hd := h.comp t ((((hasDerivAt_id' t).mul_const (b (F.position z))).const_add
    (ω (F.position z))).const_add F.t)
  refine ((hd.const_sub 3).const_sub (F.count u)).congr_deriv ?_
  simp

theorem charge_tangent (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (u : ℝ) (z : Site) (W ω b : Point 2 → ℝ) :
    Tangent (fun r : ℝ => (F.correction u z (ω + r • b) *
        F.source W (ω + r • b) (F.position z)) • F.point (F.position z))
      (fun r => (charge F u z (F.source W (ω + r • b)) (ω + r • b) * b (F.position z)) •
        F.point (F.position z)) := by
  let x := F.position z
  have hs : Continuous (fun r : ℝ => F.source W (ω + r • b) x) :=
    continuous_iff_continuousAt.mpr fun r => (source_at hν W ω b r x).continuousAt
  have hc : Continuous (fun r : ℝ => F.correction u z (ω + r • b)) :=
    continuous_iff_continuousAt.mpr fun r => (correction_at hν u z ω b r).continuousAt
  have he : Continuous (fun r : ℝ => F.t + (ω + r • b) x) :=
    continuous_const.add (continuous_const.add (continuous_id.mul continuous_const))
  refine Tangent.scaled (point_bounded hρ x) (fun r => ?_) ?_
  · refine ((correction_at hν u z ω b r).mul (source_at hν W ω b r x)).congr_deriv ?_
    simp only [charge, driveTest, Pi.mul_apply, x]
    ring
  · exact ((((continuous_drift hν).comp he).mul hs).add
      (hc.mul (((continuous_codim hν).comp he).neg.mul hs))).mul continuous_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
