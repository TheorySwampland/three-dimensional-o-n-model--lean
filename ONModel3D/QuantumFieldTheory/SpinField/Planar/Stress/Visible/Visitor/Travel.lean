module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Local

/-!
# A common translation into the positive half-space

A sufficiently large transverse velocity keeps a moving ball away
from the origin. Only finitely many additional obstacles arise from
the spectator points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

variable {m : ℕ} {p : Point 2} {r : ℝ} {y : Config 2 m}

def drift (q : ℝ) : Point 2 := ![1,q,0]

theorem drift_zero (q : ℝ) : drift q 0 = 1 := rfl

theorem drift_one (q : ℝ) : drift q 1 = q := rfl

theorem drift_two (q : ℝ) : drift q 2 = 0 := rfl

theorem radial_mono {x u : Point 2} (h : ∀ i, |x i| ≤ |u i|) :
    radius x ≤ radius u := by
  rw [← sq_le_sq₀ (show 0 ≤ radius x from Real.sqrt_nonneg _) (show 0 ≤ radius u from Real.sqrt_nonneg _),
    Geometry.radius_sq, Geometry.radius_sq, dotProduct, dotProduct]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [sq] using sq_le_sq.mpr (h i)

theorem motion_avoids (x : Point 2) (hx : x ≠ 0) (q t : ℝ)
    (hq : |x 1 / x 0| < |q|) : x + t • drift q ≠ 0 := by
  intro he
  have h₀ := congrFun he 0
  have h₁ := congrFun he 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, drift_zero, drift_one,
    Pi.zero_apply, mul_one] at h₀ h₁
  have hne : x 0 ≠ 0 := by
    intro hz
    have ht : t = 0 := by linarith
    exact hx (by simpa only [ht, zero_smul, add_zero] using he)
  have hq' : x 1 / x 0 = q := (div_eq_iff hne).mpr (by nlinarith [congrArg (fun v : ℝ => v * q) h₀])
  exact (ne_of_lt hq) (congrArg abs hq')

theorem ball_avoids (hp : r < radius p) :
    ∃ C : ℝ, ∀ q : ℝ, C < |q| → 0 ≤ p 1 * q →
      ∀ t : ℝ, 0 ≤ t → r < radius (p + t • drift q) := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, r < radius (p + t • drift 0) :=
    (show Continuous fun t : ℝ => radius (p + t • drift 0) from
      Geometry.continuous_radius.comp (by fun_prop)).continuousAt.eventually_const_lt
        (by simpa using hp)
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨(r + |p 1|) / ε, ?_⟩
  intro q hq hpq t ht
  by_cases hs : t < ε
  · refine lt_of_lt_of_le (hb (a := t) ?_) (radial_mono ?_)
    · simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg ht] using hs
    · intro i
      fin_cases i
      · exact le_rfl
      · change |p 1 + t*0| ≤ |p 1 + t*q|
        rw [← sq_le_sq]
        nlinarith [mul_nonneg ht hpq, sq_nonneg (t*q)]
      · exact le_rfl
  · have he' : r + |p 1| < t * |q| :=
      ((div_lt_iff₀ hε).mp hq).trans_le (by
        rw [mul_comm t]
        exact mul_le_mul_of_nonneg_left (not_lt.mp hs) (abs_nonneg _))
    have hr : r < |p 1 + t*q| := by
      have h := abs_add_le (p 1 + t*q) (-(p 1))
      rw [add_right_comm, add_neg_cancel, zero_add, abs_neg, abs_mul, abs_of_nonneg ht] at h
      linarith
    exact hr.trans_le ((norm_le_pi_norm (p + t • drift q) 1).trans
      (Collision.norm_le_radius _))

theorem free_drift (hp : r < radius p) (hy : Function.Injective (withCenter y)) :
    ∃ v : Point 2, v 0 = 1 ∧ ∀ t : ℝ, 0 ≤ t →
      r < radius (p + t • v) ∧ ∀ i, y i + t • v ≠ 0 := by
  obtain ⟨C,hC⟩ := ball_avoids hp
  obtain ⟨D,hD⟩ := Finite.exists_le (fun i => |y i 1 / y i 0|)
  obtain ⟨q,hq,hq',hpq⟩ : ∃ q : ℝ, C < |q| ∧ D < |q| ∧ 0 ≤ p 1 * q := by
    let L := |C| + |D| + 1
    have hL : 0 < L := by unfold L; positivity
    have hLC : C < L := by unfold L; linarith [le_abs_self C, abs_nonneg D]
    have hLD : D < L := by unfold L; linarith [le_abs_self D, abs_nonneg C]
    rcases le_total 0 (p 1) with h|h
    · exact ⟨L, hLC.trans_le (le_abs_self _), hLD.trans_le (le_abs_self _),
        mul_nonneg h hL.le⟩
    · refine ⟨-L, ?_, ?_, mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.mpr hL.le)⟩
      · simpa only [abs_neg, abs_of_pos hL] using hLC
      · simpa only [abs_neg, abs_of_pos hL] using hLD
  refine ⟨drift q,rfl,fun t ht => ⟨hC q hq hpq t ht,fun i => ?_⟩⟩
  exact motion_avoids _ (fun he => (Fin.cons_injective_iff.mp hy).1 ⟨i,he⟩)
    q t ((hD i).trans_lt hq')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
