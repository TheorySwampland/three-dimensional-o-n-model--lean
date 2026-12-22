module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Inversion
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Total variation and preservation of the moments in one window

The absolute sum is twice the total variation distance. A summable
factorial majorant gives the same convergence with a fixed falling
factorial inserted, including normalization at order zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram.XY
open StatisticalMechanics.PhaseDiagram.XY.Current
open scoped Topology ENNReal

variable {ι : Type*} {P : ι → ProbabilityMeasure Counts} {l : Filter ι} [l.NeBot]
  {B : Type} [Fintype B] {j : B ↪ LatticeArrow} {M : (B → ℕ) → ℝ}

namespace WindowLimit

theorem summable_atom (h : WindowLimit P l j M) : Summable (atom M) := by
  obtain ⟨A,C,hb⟩ := h.bound
  exact Summable.of_nonneg_of_le h.atom_nonneg (h.atom_le hb) ((summable_weight A).mul_left C)

omit [l.NeBot] in
theorem tendsto_event (h : WindowLimit P l j M) (s : Set (B → ℕ)) :
    Tendsto (fun i => (P i).toMeasure.real (sample j ⁻¹' s)) l
      (𝓝 (∑' k, s.indicator (atom M) k)) := by
  obtain ⟨A,C,hb⟩ := h.bound
  simp only [real_sample_eq_tsum]
  apply tendsto_tsum_of_dominated_convergence ((summable_weight A).mul_left C)
  · intro k
    by_cases hk : k ∈ s
    · simp only [Set.indicator_of_mem hk]
      exact h.tendsto_atom k
    · simp only [Set.indicator_of_notMem hk]
      exact tendsto_const_nhds
  filter_upwards [hb] with i hi k
  by_cases hk : k ∈ s
  · rw [Set.indicator_of_mem hk, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact hi.atom_le k
  · rw [Set.indicator_of_notMem hk, norm_zero]
    exact measureReal_nonneg.trans (hi.atom_le k)

theorem totalVariation (h : WindowLimit P l j M) :
    Tendsto (fun i => ∑' k, |(P i).toMeasure.real (observation j k) - atom M k|) l (𝓝 0) := by
  obtain ⟨A,C,hb⟩ := h.bound
  let g := fun _ : B → ℕ => (0 : ℝ)
  have hg : ∑' k, g k = 0 := tsum_zero
  rw [← hg]
  apply tendsto_tsum_of_dominated_convergence ((summable_weight A).mul_left (2 * C))
  · intro k
    simpa only [sub_self, abs_zero, g] using ((h.tendsto_atom k).sub_const (atom M k)).abs
  filter_upwards [hb] with i hi k
  rw [Real.norm_eq_abs, abs_abs, mul_assoc, two_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (h.atom_nonneg k)]
  exact add_le_add (hi.atom_le k) (h.atom_le hb k)

theorem hasSum_atom (h : WindowLimit P l j M) : HasSum (atom M) 1 := by
  have ht := h.tendsto_event Set.univ
  simp only [Set.preimage_univ, measureReal_def, measure_univ, ENNReal.toReal_one,
    Set.indicator_univ] at ht
  exact (tendsto_nhds_unique ht tendsto_const_nhds) ▸ h.summable_atom.hasSum

theorem hasSum_factorial (h : WindowLimit P l j M) (k : B → ℕ) :
    HasSum (fun r => falling r k * atom M r) (M k) := by
  obtain ⟨A,C,hb⟩ := h.bound
  let f := fun i r => falling r k * (P i).toMeasure.real (observation j r)
  have hs := (summable_falling_weight A k).mul_left C
  have hu (i) (hi : FactorialBound (P i) j A C) (r) :
      f i r ≤ C * (falling r k * Current.weight A r) := by
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hi.atom_le r) (falling_nonneg _ _)
  have hn (i r) : 0 ≤ f i r := mul_nonneg (falling_nonneg _ _) measureReal_nonneg
  have ht := tendsto_tsum_of_dominated_convergence (f := f) hs
    (fun r => (h.tendsto_atom r).const_mul (falling r k))
    (hb.mono fun i hi r => by rw [Real.norm_eq_abs, abs_of_nonneg (hn i r)]; exact hu i hi r)
  have he : (fun i => ∑' r, f i r) =ᶠ[l] (fun i => factorialMoment (P i) j k) := by
    filter_upwards [hb] with i hi
    exact (integral_sample_of_summable (P i) j (fun r => falling_nonneg r k)
      (Summable.of_nonneg_of_le (hn i) (hu i hi) hs)).2.symm
  have hm : Summable (fun r => falling r k * atom M r) := by
    apply Summable.of_nonneg_of_le (fun r => mul_nonneg (falling_nonneg _ _) (h.atom_nonneg r)) _ hs
    intro r
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (h.atom_le hb r) (falling_nonneg _ _)
  exact (tendsto_nhds_unique (ht.congr' he) (h.tendsto k)) ▸ hm.hasSum

def pmf (h : WindowLimit P l j M) : PMF (B → ℕ) :=
  ⟨fun k => ENNReal.ofReal (atom M k), by
    have he : ∑' k, ENNReal.ofReal (atom M k) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg h.atom_nonneg h.summable_atom,
        h.hasSum_atom.tsum_eq, ENNReal.ofReal_one]
    exact he ▸ CompleteLattice.summable.hasSum⟩

def law (h : WindowLimit P l j M) : ProbabilityMeasure (B → ℕ) :=
  ⟨h.pmf.toMeasure, inferInstance⟩

theorem singleton (h : WindowLimit P l j M) (k : B → ℕ) :
    h.law.toMeasure.real {k} = atom M k := by
  rw [measureReal_def, show h.law.toMeasure {k} = ENNReal.ofReal (atom M k) from
    h.pmf.toMeasure_apply_singleton k (measurableSet_singleton k),
    ENNReal.toReal_ofReal (h.atom_nonneg k)]

theorem tendsto_law (h : WindowLimit P l j M) (s : Set (B → ℕ)) :
    Tendsto (fun i => (P i).toMeasure.real (sample j ⁻¹' s)) l
      (𝓝 (h.law.toMeasure.real s)) := by
  rw [real_eq_tsum _ s, funext h.singleton]
  exact h.tendsto_event s

end WindowLimit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
