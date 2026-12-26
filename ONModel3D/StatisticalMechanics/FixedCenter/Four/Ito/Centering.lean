module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Step
import Mathlib.Tactic

/-! A centered quadratic increment times a bounded predictable coefficient
has mean zero against each square-integrable function of the past. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh MeasureTheory Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {Δ : ℝ}

def Past (j : Fin m) (g : Sample m ι → ℝ) : Prop :=
  ∀ W W', (∀ l < j, W l = W' l) → g W' = g W

omit [Fintype ι] [DecidableEq ι] in
theorem past_X {W W' : Sample m ι} {j : Fin m} (hw : ∀ l < j, W l = W' l)
    {k : ℕ} (hk : k ≤ j.val) : X W' k = X W k := by
  exact sum_congr rfl fun l hl => (hw l (Fin.lt_def.mpr
    ((mem_filter.mp hl).2.trans_le hk))).symm

theorem centered_orthogonal (hΔ : 0 < Δ) {j : Fin m} {g : Sample m ι → ℝ}
    (hg : MemLp g 2 (law m ι Δ)) (hp : Past j g)
    (A : State ι → ι → ι → ℝ) (ha : ∀ i l, Continuous (fun x => A x i l))
    {M : ℝ} (hb : ∀ x i l, |A x i l| ≤ M) :
    (∫ W, g W * centered Δ (A (X W j.val)) (W j) ∂law m ι Δ) = 0 := by
  let u (i l : ι) (W : Sample m ι) := g W * A (X W j.val) i l
  have hu (i l) : Integrable (u i l) (law m ι Δ) := by
    have h' : MemLp (fun W : Sample m ι => A (X W j.val) i l) 2 (law m ι Δ) :=
      MemLp.of_bound ((ha i l).comp (continuous_X j.val)).measurable.aestronglyMeasurable M
        (ae_of_all _ fun W => by rw [Real.norm_eq_abs]; exact hb _ i l)
    exact hg.integrable_mul h'
  have hpu (i l) : Past j (u i l) := by
    intro W W' hw
    simp only [u, hp W W' hw, past_X hw le_rfl]
  have hi (i l) : Integrable (fun W => u i l W * innovation Δ i l (W j)) (law m ι Δ) :=
    integrable_increment Δ j (hu i l) (hpu i l) (integrable_innovation Δ i l)
  have hs (i) : Integrable (fun W => ∑ l, u i l W * innovation Δ i l (W j)) (law m ι Δ) :=
    integrable_finsetSum univ (fun l _ => hi i l)
  simp only [centered, mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun i _ => hs i)]
  refine sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ (fun l _ => hi i l)]
  refine sum_eq_zero fun l _ => ?_
  rw [integral_increment Δ j (hu i l) (hpu i l) (integrable_innovation Δ i l),
    integral_innovation hΔ, mul_zero]

variable {f : Scalar ι} {V : Vector ι} {b C : ℝ} {n : ℕ} {j k : Fin (2*n)}

theorem past_fluctuation (f : Scalar ι) (V : Vector ι) (b : ℝ) (hk : k < j) :
    Past j (fluctuation f V b n k) := by
  intro W W' hw
  simp only [fluctuation, past_X hw (Fin.le_def.mp hk.le), hw k hk]

theorem Control.orthogonal (h : Control b f V C) (hb : 0 < b) (hn : 0 < n)
    (h1 : size b n ≤ 1) (hk : k ∈ later n) (hj : j ∈ later n) (hkj : k < j) :
    (∫ W, fluctuation f V b n k W * fluctuation f V b n j W ∂law (2*n) ι (size b n)) = 0 := by
  have hs := (time_mem hb hn hj).1
  exact centered_orthogonal (size_pos hb hn) (h.fluctuation_moment hb hn h1 hk).mem
    (past_fluctuation f V b hkj) _ (h.continuous_coefficient hs) (h.coefficient_le hs)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
