module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Smoothing.Grid
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A finite version of the smoothing step in xy-cft/drift/collision.md.
First choose a radius from the uniform continuity of the fixed density.
Only after the shrinking window is given do we choose the lattice used
to translate it, with no common derivative bound on these windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest Spacing)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt shiftProbe)

variable {p f : RealTest} {x : Point 2} {r δ ε : ℝ}

/-- A common additive modulus, including the boundary of the support. -/
private theorem modulus (hp : HasCompactSupport ⇑p) (hr : 0 < r) (hε : 0 < ε) :
    ∃ a : Spacing, a.val ≤ r ∧ ∀ v y, dist v y ≤ a.val → p v ≤ p y + ε / 2 := by
  obtain ⟨d,hd,h⟩ := Metric.uniformContinuous_iff.mp
    (hp.uniformContinuous_of_continuous p.continuous) _ (half_pos hε)
  refine ⟨⟨min r (d/2), lt_min hr (half_pos hd)⟩, min_le_left _ _, fun v y hv => ?_⟩
  have h₁ := h (hv.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd)))
  rw [Real.dist_eq] at h₁
  linarith only [(abs_lt.mp h₁).2]

private theorem average_le (hp : IsUnitBumpAt p x r) (hf : IsUnitBumpAt f x δ)
    (h₁ : ∀ v y, dist v y ≤ δ → p v ≤ p y + ε / 2)
    (a : Spacing) (h₂ : ∀ v y, dist v y ≤ a.val → f v ≤ f y + ε / 2)
    (y : Point 2) (hi : Integrable (fun v => p v * f (y - rounded a (v-x)))) :
    (∫ v, p v * f (y - rounded a (v-x))) ≤ p y + ε := by
  have hf' : Integrable (fun v => f (x+y-v)) :=
    (f.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport).comp_sub_left (x+y)
  have hp' : Integrable (⇑p) := p.continuous.integrable_of_hasCompactSupport hp.hasCompactSupport
  have hdom (v : Point 2) : p v * f (y - rounded a (v-x)) ≤
      (p y + ε/2) * f (x+y-v) + ε/2 * p v := by
    have hround : f (y - rounded a (v-x)) ≤ f (x+y-v) + ε/2 := by
      apply h₂
      rw [show x+y-v = y-(v-x) by abel, dist_sub_left]
      exact rounded_dist _ _
    have hlocal : p v * f (x+y-v) ≤ (p y + ε/2) * f (x+y-v) := by
      by_cases hz : f (x+y-v) = 0
      · rw [hz, mul_zero, mul_zero]
      have hv : dist (x+y-v) x ≤ δ := Metric.mem_closedBall.mp (hf.support hz)
      rw [dist_eq_norm, show x+y-v-x = y-v by abel, ← dist_eq_norm, dist_comm] at hv
      exact mul_le_mul_of_nonneg_right (h₁ v y hv) (hf.nonneg _)
    refine (mul_le_mul_of_nonneg_left hround (hp.nonneg v)).trans ?_
    rw [mul_add,mul_comm (p v) (ε/2)]
    exact add_le_add hlocal le_rfl
  refine (integral_mono hi ((hf'.const_mul (p y + ε/2)).add (hp'.const_mul (ε/2))) hdom).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hf'.const_mul _) (hp'.const_mul _), integral_const_mul, integral_const_mul,
    integral_sub_left_eq_self f volume (x+y), hf.mass, hp.mass]
  ring

/-- The correcting plateau depends on the fixed window and radius alone. -/
theorem smoothing : Smoothing := by
  intro p x r hr hp
  let b : ContDiffBump x := ⟨3*r,4*r,by positivity,by linarith⟩
  let u : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hu : Window u := ⟨b.hasCompactSupport,b.nonneg'⟩
  refine ⟨u,hu,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,h₁⟩ := modulus hp.hasCompactSupport hr hε
  refine ⟨δ.val,δ.property,fun f hf => ?_⟩
  obtain ⟨a,ha,h₂⟩ := modulus hf.hasCompactSupport hr hε
  obtain ⟨n,c,w,hc,hm,hw,hgrid⟩ := grid_average hp a ha
  refine ⟨n,c,w,hc,hm,hw,fun y => ?_⟩
  rw [add_apply, smul_apply, smul_eq_mul]
  by_cases hy : dist y x ≤ 3*r
  · have he : u y = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall.mpr hy)
    rw [he,mul_one]
    obtain ⟨hi,ht⟩ := hgrid (fun v => f (y-v))
    exact ht.trans_le (average_le hp hf h₁ a h₂ y hi)
  · have hz (i : Fin n) : shiftProbe (w i) f y = 0 := by
      by_contra hn
      have hd : dist y (x+w i) ≤ δ.val := Metric.mem_closedBall.mp ((hf.shift (w i)).support hn)
      have hh := dist_triangle y (x+w i) x
      rw [dist_eq_norm (x+w i) x,add_sub_cancel_left] at hh
      exact hy (by linarith only [hd,hh,(hw i).2,hδ])
    simp only [hz, mul_zero, Finset.sum_const_zero]
    exact add_nonneg (hp.nonneg _) (mul_nonneg hε.le (hu.2 _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
