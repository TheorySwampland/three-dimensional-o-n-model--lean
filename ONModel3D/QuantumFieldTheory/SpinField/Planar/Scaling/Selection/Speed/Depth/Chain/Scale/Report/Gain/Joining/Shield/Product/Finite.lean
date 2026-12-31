module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Group
public import UniqueCFT.Lattice.Report.Law
import Mathlib.Tactic.Linarith

/-! One finite alphabet of stopped letters. Atomwise convergence gives
uniform estimates on the whole cube of tests, even when tests depend
on the sampled law. A shared private channel may have zero outputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open UniqueCFT.Report (Law)
open Filter
open scoped Topology

namespace Letter

variable {A Ω Ω' Y : Type} [Fintype A] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Y] {p q : Law A}
    {μ : Measure Ω} {ν : Measure Ω'} {r : Ω → Y} {s : Ω' → Y} {χ C D ε : ℝ}

/-- A common postprocessing of two bottom-letter laws. -/
def Process (p q : Law A) (μ : Measure Ω) (ν : Measure Ω')
    (r : Ω → Y) (s : Ω' → Y) : Prop :=
  ∀ f : Y → ℝ, Bounded f → ∃ g : A → ℝ, (∀ x, g x ∈ Set.Icc 0 1) ∧
    (∫ x, f (r x) ∂μ) = p.mean g ∧ (∫ x, f (s x) ∂ν) = q.mean g

def Power (p q : Law A) (C χ : ℝ) : Prop :=
  ∀ g : A → ℝ, (∀ x, g x ∈ Set.Icc 0 1) → p.mean g ≤ C * (q.mean g)^χ

theorem Process.compare (h : Process p q μ ν r s) (hp : Power p q C χ)
    (f : Y → ℝ) (hf : Bounded f) :
    (∫ x, f (r x) ∂μ) ≤ C * (∫ x, f (s x) ∂ν)^χ := by
  obtain ⟨g,hg,he,he'⟩ := h f hf
  rw [he,he']
  exact hp g hg

theorem Process.close (h : Process p q μ ν r s)
    (he : ∑ x, |q.mass x - p.mass x| ≤ ε) (f : Y → ℝ) (hf : Bounded f) :
    (∫ x, f (s x) ∂ν) ≤ (∫ x, f (r x) ∂μ) + ε := by
  obtain ⟨g,hg,hx,hy⟩ := h f hf
  rw [hx,hy,← sub_le_iff_le_add',Law.mean,Law.mean,← sum_sub_distrib]
  refine (sum_le_sum ?_).trans he
  intro x _
  rw [← sub_mul]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hg x).1).trans
    (mul_le_of_le_one_right (abs_nonneg _) (hg x).2)

private theorem twice {g : A → ℝ} (h : ∀ x, p.mass x ≤ 2*q.mass x)
    (hg : ∀ x, g x ∈ Set.Icc 0 1) : p.mean g ≤ 2*q.mean g := by
  rw [Law.mean,Law.mean,mul_sum]
  exact sum_le_sum fun x _ => (mul_le_mul_of_nonneg_right (h x) (hg x).1).trans_eq (mul_assoc ..)

theorem Power.relax {p' q' : Law A} (h : Power p q C χ) (hc : 0 ≤ C) (hχ : 0 ≤ χ)
    (hp : ∀ x, p'.mass x ≤ 2*p.mass x) (hq : ∀ x, q.mass x ≤ 2*q'.mass x)
    (hD : 2*C*2^χ ≤ D) : Power p' q' D χ := by
  intro g hg
  have hn := q.mean_nonneg (fun x => (hg x).1)
  have hn' := q'.mean_nonneg (fun x => (hg x).1)
  refine (twice hp hg).trans ?_
  calc
    _ ≤ 2*(C*(2*q'.mean g)^χ) := by
      exact mul_le_mul_of_nonneg_left ((h g hg).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hn (twice hq hg) hχ) hc)) (by norm_num)
    _ = 2*C*2^χ * (q'.mean g)^χ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hn']
      simp only [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hD (Real.rpow_nonneg hn' _)

variable {ι : Type*} {l : Filter ι} {P Q : ι → Law A}

theorem Power.eventually (h : Power p q C χ) (hc : 0 ≤ C) (hχ : 0 ≤ χ)
    (hp : ∀ x, Tendsto (fun i => (P i).mass x) l (𝓝 (p.mass x)))
    (hq : ∀ x, Tendsto (fun i => (Q i).mass x) l (𝓝 (q.mass x)))
    (hD : 2*C*2^χ ≤ D) :
    ∀ᶠ i in l, Power (P i) (Q i) D χ := by
  have ha : ∀ᶠ i in l, ∀ x, (P i).mass x ≤ 2*p.mass x :=
    eventually_all.mpr fun x => (hp x).eventually_le_const (by linarith only [p.positive x])
  have hb : ∀ᶠ i in l, ∀ x, q.mass x ≤ 2*(Q i).mass x :=
    eventually_all.mpr fun x => ((hq x).const_mul 2).eventually_const_le
      (by linarith only [q.positive x])
  filter_upwards [ha,hb] with i hi hj
  exact h.relax hc hχ hi hj hD

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
