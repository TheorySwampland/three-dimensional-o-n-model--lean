module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Site
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State.Cell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Clear

/-! The mean in the lattice limit, at arbitrary fixed mesh. There is no separation
condition between the windows in the trace-zero expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Duration (tables cellMass)
open Mark (Converges Masses)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N} {D g : ℕ} {V : Type} (E : Frame N)

/-- Product of the sampled diagonal labels in a subset of the cells. -/
def doubles (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (D R g : ℕ)
    (z : V → Cell) (c : V → ZMod 3) (S : Finset V) (s : SpinConfiguration N) : ℂ :=
  ∏ v ∈ S, (tensor E (c v) (bump g (z v))).value i j ν (4 * D + 1) R s

theorem continuous_doubles (D R g : ℕ) (z : V → Cell) (c : V → ZMod 3) (S : Finset V) :
    Continuous (doubles E i j ν D R g z c S) :=
  continuous_finsetProd _ fun _ _ => Chain.continuous_paint _ _ _

variable [Fintype V]

def weight (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R g : ℕ)
    (z : V → Cell) (x : V → Site) : ℝ :=
  (∏ v, bump g (z v) (Tensor.point R (x v)) / (R : ℝ) ^ 3) / double i j ν R ^ Fintype.card V

theorem value_sum (D R g : ℕ) (z : Cell) (c : ZMod 3) (s : SpinConfiguration N) :
    (tensor E c (bump g z)).value i j ν (4 * D + 1) R s =
      (∑ x ∈ box ((4 * D + 1) * R),
        ((bump g z (Tensor.point R x) / (R : ℝ) ^ 3 : ℝ) : ℂ) * point E c (s x)) /
        double i j ν R := by
  rw [Chain.Paint.value, Chain.sample_sum _ (fun _ => by simp)]
  simp only [spin]
  rfl

theorem doubles_sum (D R g : ℕ) (z : V → Cell) (c : V → ZMod 3) (s : SpinConfiguration N) :
    doubles E i j ν D R g z c univ s = ∑ x ∈ tables (4 * D + 1) R V,
      (weight i j ν R g z x : ℂ) * ∏ v, point E (c v) (s (x v)) := by
  simp only [doubles, value_sum,
    prod_div_distrib, prod_const, card_univ, prod_univ_sum, sum_div, tables]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, weight]
  push_cast
  ring

variable {h : Threshold.BoundaryState β ν} {M : Masses} {A : Filter (ℕ × ℕ)}

theorem mean_cell (h : Threshold.BoundaryState β ν) (i j : Fin N) (D R k g : ℕ)
    (e : V ≃ Fin (Fintype.card V)) (z : V → Cell) (c : V → ZMod 3) :
    mean (cellMass h i j D R k g V e) z c = ∑ x ∈ tables (4 * D + 1) R V,
      weight i j ν R g z x * ∑ σ ∈ neutral c, (3 / 2) ^ turns σ *
        Circle.load h i j k (x ∘ e.symm) (e.permCongr σ) := by
  simp only [mean, cellMass, tables, weight, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun σ _ => by ring

theorem tendsto_torus (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (D R g : ℕ) (e : V ≃ Fin (Fintype.card V)) (z : V → Cell) {c : V → ZMod 3}
    (hc : ∀ v, c v ≠ 0) :
    Tendsto (fun k => (mean (cellMass h i j D R k g V e) z c : ℂ)) atTop
      (𝓝 (∫ s, doubles E i j ν D R g z c univ s ∂ν.toMeasure)) := by
  simp only [doubles_sum, mean_cell, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [integral_finsetSum _ ?_]
  · refine tendsto_finsetSum _ fun x _ => ?_
    rw [integral_const_mul]
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using
      (tendsto_point E h hij e x hc).const_mul (weight i j ν R g z x : ℂ)
  · exact fun x _ => (continuous_const.mul (continuous_finsetProd _ fun v _ =>
      continuous_point E (c v) (x v))).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Realization of the mean by a spin observable on the boundary state. -/
theorem tendsto_doubles (hij : i ≠ j) (hA : A ≤ State.lattice)
    (hm : Converges h i j D A M) {z : V → Cell} {c : V → ZMod 3}
    (hz : ∀ v, z v ∈ cube D g) (hc : ∀ v, c v ≠ 0) :
    Tendsto (fun a : ℕ × ℕ => ∫ s, doubles E i j ν D a.1 g z c univ s ∂ν.toMeasure)
      A (𝓝 (mean (M g V) z c : ℂ)) := by
  let F : ℕ × ℕ → ℂ := fun a =>
    (mean (cellMass h i j D a.1 a.2 g V (Fintype.equivFin V)) z c : ℂ)
  let G : ℕ × ℕ → ℂ := fun a => ∫ s, doubles E i j ν D a.1 g z c univ s ∂ν.toMeasure
  have hF : Tendsto F A (𝓝 (mean (M g V) z c : ℂ)) := by
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
    exact tendsto_finsetSum _ fun σ hσ =>
      (hm g V z σ hz (mem_filter.mp hσ).2.1).const_mul _
  have hG : Tendsto (fun a => G a - F a) A (𝓝 0) := by
    refine Tendsto.mono_left ?_ hA
    intro U hU
    refine State.lattice_iff.mpr (.of_forall fun R => ?_)
    have hR := (tendsto_torus E h hij D R g (Fintype.equivFin V) z hc).const_sub (G (R, 0))
    change Tendsto _ _ (𝓝 (G (R, 0) - G (R, 0))) at hR
    rw [sub_self] at hR
    exact hR hU
  simpa only [sub_add_cancel, zero_add] using hG.add hF

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end
