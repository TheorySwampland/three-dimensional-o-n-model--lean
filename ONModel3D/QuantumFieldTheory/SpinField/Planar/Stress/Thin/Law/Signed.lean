module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Law.Positive

/-! # Uniform signed estimates with one removable truncation error -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ} {C : ℝ}

open OrderedPhase Laplace
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {f : SpinTest 1}

def pos (q : ℕ) (f : SpinTest 1) (i : Site) : ℝ := max (f (point q i) 0) 0
def neg (q : ℕ) (f : SpinTest 1) (i : Site) : ℝ := max (-f (point q i) 0) 0

theorem sample_pos (hq : 1 ≤ q) (hf : sampleSeminorm 1 f ≤ 1) :
    Sample (box (q^2)) q (pos q f) :=
  sample_of_le hq hf (fun _ _ => le_max_right _ _)
    (fun _ _ => max_le (le_abs_self _) (abs_nonneg _))

theorem sample_neg (hq : 1 ≤ q) (hf : sampleSeminorm 1 f ≤ 1) :
    Sample (box (q^2)) q (neg q f) :=
  sample_of_le hq hf (fun _ _ => le_max_right _ _)
    (fun _ _ => max_le (neg_le_abs _) (abs_nonneg _))

theorem grid_eq_sub (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ) (f : SpinTest 1)
    (σ : SpinConfiguration 2) :
    grid ν s q σ f =
      observed (H ν s) (box (q^2)) q (pos q f) σ -
      observed (H ν s) (box (q^2)) q (neg q f) σ := by
  simp only [grid_apply, reading, observed, Laplace.read, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← sub_mul, ← mul_sub, weight, projectTest_apply]
  simp only [scale, pos, neg, max_zero_sub_max_neg_zero_eq_self]

theorem integral_estimate (hb : Bounds ν.toMeasure (H ν s) (Hπ ν s) C)
    (ht : HalfTurn ν.toMeasure (H ν s) (Hπ ν s)) (hq : 1 ≤ q)
    (hf : sampleSeminorm 1 f ≤ 1)
    {k : ℕ} {D : ℝ} (hD : 0 ≤ D) {F : ℝ → ℝ}
    (hi : Integrable (fun ω => F (ω f)) (law ν s q).toMeasure)
    (hp : ∀ x, F x ≤ |x|^k) (hs : ∀ x, F x ≤ D * x^2) :
    (∫ ω, F (ω f) ∂(law ν s q).toMeasure) ≤
      2 * (bound C k + 16 * D * (penalty C / q)) := by
  have hm := (measurable_grid hb q).aemeasurable (μ := ν.toMeasure)
  rw [law, ProbabilityMeasure.toMeasure_map] at hi ⊢
  rw [integral_map hm hi.aestronglyMeasurable]
  rw [integrable_map_measure hi.aestronglyMeasurable hm] at hi
  let M (p : Site → ℝ) (σ : SpinConfiguration 2) :=
    majorant k D (observed (H ν s) (box (q^2)) q p σ)
      (observed (Hπ ν s) (box (q^2)) q p σ)
  have hM (p : Site → ℝ) : Integrable (M p) ν.toMeasure :=
    (bounded_majorant hb k D).integrable _
  refine (integral_mono hi ((hM (pos q f)).add (hM (neg q f))) ?_).trans ?_
  · intro σ
    change F (grid ν s q σ f) ≤ _
    rw [grid_eq_sub]
    exact majorant_sub hD (hp _) (hs _)
  simp only [Pi.add_apply]
  rw [integral_add (hM _) (hM _), two_mul]
  exact add_le_add ((sample_pos hq hf).integral_majorant hq hb ht k hD)
    ((sample_neg hq hf).integral_majorant hq hb ht k hD)

theorem integrable_law_sq (hb : Bounds ν.toMeasure (H ν s) (Hπ ν s) C)
    (q : ℕ) (f : SpinTest 1) :
    Integrable (fun ω => (ω f)^2) (law ν s q).toMeasure := by
  rw [law, ProbabilityMeasure.toMeasure_map,
    integrable_map_measure (show Continuous (fun ω : SpinField.Field 1 => (ω f)^2) from
      (continuous_eval_const f).pow 2).aestronglyMeasurable
      (measurable_grid hb q).aemeasurable]
  simpa only [Function.comp_def, grid_apply, reading] using
    ((hb.bounded_read (box (q^2)) (weight q (projectTest 0 f))).pow 2).integrable _

def variance (C : ℝ) : ℝ := 2 * (bound C 2 + 16 * penalty C)

theorem variance_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ variance C :=
  mul_nonneg (by norm_num) (add_nonneg (bound_nonneg C _)
    (mul_nonneg (by norm_num) (penalty_nonneg hC)))

theorem sq_unit (hb : Bounds ν.toMeasure (H ν s) (Hπ ν s) C)
    (ht : HalfTurn ν.toMeasure (H ν s) (Hπ ν s)) (hq : 1 ≤ q)
    (hf : sampleSeminorm 1 f ≤ 1) :
    (∫ ω, (ω f)^2 ∂(law ν s q).toMeasure) ≤ variance C := by
  have h := integral_estimate hb ht hq hf (D := 1) (k := 2) zero_le_one
    (F := fun x => x^2) (integrable_law_sq hb q f) (by simp) (by simp)
  rw [mul_one] at h
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (div_le_self (penalty_nonneg hb.nonneg) hq') (by norm_num)))
    (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
