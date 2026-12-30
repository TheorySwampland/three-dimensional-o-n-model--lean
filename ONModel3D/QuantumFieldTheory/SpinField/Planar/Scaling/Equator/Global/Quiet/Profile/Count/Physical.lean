module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Corrected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Gap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In physical coordinates the price of the annular trace has no
volume loss. The divergence error acquires four powers of the inner
radius before it is propagated to the outer wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open NonGaussian Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Selection.Observation.Estimate.Single (spin gain)
open Rigid.Special.WallFilter (m m_nonneg)

variable {ν : State} {R u v P e : ℝ} {N M : ℕ} {A : Observable} {Y : Fin 3 → Observable}
    {f g : Site → ℝ}

theorem Prepared.trace (p : Prepared R u P e A Y) (hf : Cut R u M f) (hg : Cut R v N g) :
    charge (inner R u) (g-f) A ≤ volumeCost * P := by
  have h := charge_le (f := g-f) p.scale p.room zero_le_one
    (fun z _ => (hf.change hg z).trans_eq (one_mul _).symm) A
  rw [mul_one,mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left p.price volumeCost_pos.le)

theorem Prepared.remainder (p : Prepared R u P e A Y) (hf : Cut R u M f) (hg : Cut R v N g) :
    (∑ j, charge (inner R u) (fun z => (g-f) z * dilation R j z) (Y j)) ≤
      volumeCost * 32 * e := by
  have hu := p.radius.1
  have h (j : Fin 3) := charge_le (f := fun z => (g-f) z * dilation R j z)
    p.scale p.room (show 0 ≤ 32*u by positivity) (fun z hz => by
      rw [abs_mul,mul_comm]
      exact mul_le_mul (dilation_bound p.scale p.room hz j) (hf.change hg z)
        (abs_nonneg _) (by positivity)) (Y j)
  refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
  rw [← Finset.mul_sum]
  calc
    _ = volumeCost * 32 * (u^4 * m (u/64*R) Y) := by unfold m inner; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (m_nonneg ..) (pow_le_one₀ hu.le p.radius.2)).trans p.error)
      (mul_nonneg volumeCost_pos.le (by norm_num))

theorem Estimate.physical (E : Estimate ν) (p : Prepared R u P e A Y)
    (hf : Cut R u M f) (hg : Cut R v N g) (hv : v ∈ Icc u (2*u)) :
    let b := beta ν (flux M f (dilation R) Y A) - beta ν (flux N g (dilation R) Y A)
    let r := inner R u
    let D := E.B * (volumeCost * P)
    let δ := E.B * (volumeCost * 32 * e)
    |b| ≤ D + δ ∧ ∀ n ≥ E.c*(4096*r), ∀ i,
      let cost := (D * gain E.α (4096*r) n + E.B*δ) * leg ν n
      prediction (mark (layer r (g-f) A) i - b • spin i) n ≤ cost ∧
      prediction (opposite r (g-f) A i - b • spin i) n ≤ cost := by
  intro b r D δ
  have h := E.gap (inner_bounds p.room).1 p.scalar p.inner_scalar p.vector p.inner_vector
    hf.support hg.support (hf.gap hg p.scale p.room hv) (dilation R)
  have h₁ := mul_le_mul_of_nonneg_left (p.trace hf hg) E.positive.le
  have h₂ := mul_le_mul_of_nonneg_left (p.remainder hf hg) E.positive.le
  refine ⟨h.1.trans (add_le_add h₁ h₂),?_⟩
  intro n hn i cost
  have hk := mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ gain E.α (4096*r) n from
      Real.rpow_nonneg (by positivity) _)) (mul_le_mul_of_nonneg_left h₂ E.positive.le))
    (leg_pos E.test.free n).le
  exact ⟨(h.2 n hn i).1.trans hk,(h.2 n hn i).2.trans hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
