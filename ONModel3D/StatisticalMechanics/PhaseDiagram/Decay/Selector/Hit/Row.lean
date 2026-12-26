module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Triple
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Base
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Square
import Mathlib.Tactic

/-! Additional magnetic pairs on a fixed nonnegative window. The loss in the row
estimate tends to zero by the fourth cumulant. This gives the higher magnetic
moments needed in plateau/hit.md, with or without the two root labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Set
open Far.Domination (link lookOn continuous_lookOn tendsto_mean tendsto_reading)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {y : Site}
  {M : SpinConfiguration N → Fin N → ℝ} {G : SpinConfiguration N → Fin N → Fin N → ℝ}
  {δ c : ℝ} {i j : Fin N}

open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Far (square square_nonneg)
open scoped ComplexConjugate

variable {X Y : SpinConfiguration N → ℂ} {a b : ℝ}

open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (corner point)

variable {l u : Fin 3 → ℝ} {ψ f : Space → ℝ} {L R : ℕ}

open Chain (sample newton)
open Duration (Window)

open Chain (coefficient)
open Metric

variable {w : Window} {p : ℕ}

open Graph.State (two deficit)
variable {P : Multiset Window}

theorem two_square (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (w : Window) :
    two i j ν w w = square ν (Duration.window i j w) := by
  rw [two, Duration.windowed_re, square]
  simp only [Duration.spread, Multiset.map_singleton, Multiset.prod_singleton, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem deficit_eq (h : Threshold.BoundaryState β ν) (hs : tsupport f ⊆ ball 0 L)
    (hR : 1 ≤ R) :
    let w := sample R L f
    deficit i j ν w w w =
      -(∑ u ∈ box (L * R), ∑ v ∈ box (L * R), ∑ x ∈ box (L * R), ∑ y ∈ box (L * R),
        f (point R u) * f (point R v) * f (point R x) * f (point R y) * Tensor.cumulant i j ν u v x y) /
          (2 * (R:ℝ)^12) := by
  dsimp only
  have hS : (sample R L f).support ⊆ box (L * R) := fun _ hx => (Chain.sample_support hx).1
  have he := Ratio.Far.windowed_cumulant (i := i) (j := j) h.stationary hS hS
  rw [deficit, ← sq]
  change Duration.two i j ν _ _ ^ 2 - _ = _
  rw [← neg_sub, he, neg_div, neg_inj]
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [Chain.sample_eq hR hs]
  have : (0:ℝ) < R := by exact_mod_cast hR
  field_simp

theorem deficit_small (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hr : Chain.IsFree i j ν)
    (hf : Continuous f) (hs : tsupport f ⊆ ball 0 L) :
    Tendsto (fun R => deficit i j ν (sample R L f) (sample R L f) (sample R L f) /
      axial i j ν R ^ 2) atTop (𝓝 0) := by
  obtain ⟨K, hK, hB⟩ := Far.Capacity.exists_sup hf hs
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Tensor.wick_small hr.wick L hK hε, eventually_ge_atTop 1] with R h1 hR
  have ha := Growth.axial_pos h hij R
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h2 (x : Site) := hB (point R x)
  have h3 := h1 _ _ _ _ h2 h2 h2 h2
  rw [Real.dist_eq, sub_zero, deficit_eq h hs hR, abs_div, abs_div, abs_neg,
    abs_of_pos (sq_pos_of_pos ha), abs_of_pos (by positivity : 0 < 2 * (R:ℝ)^12),
    div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  refine h3.trans_lt ?_
  nlinarith [show 0 < ε * ((R:ℝ)^6 * axial i j ν R)^2 by positivity]

/-- At a vanishing base mass the row is also zero, so its multiplier may be set
to the two-point function. -/
def factor (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (w : Window)
    (P : Multiset Window) : ℝ :=
  if Graph.State.mass i j ν w P = 0 then two i j ν w w else
    Graph.State.mass i j ν w (w ::ₘ P) / Graph.State.mass i j ν w P

theorem step (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hw : 0 ≤ w)
    (hP : ∀ p ∈ P, 0 ≤ p) :
    Graph.State.mass i j ν w (w ::ₘ P) = factor i j ν w P * Graph.State.mass i j ν w P := by
  rw [factor]
  split_ifs with hm
  · rw [hm, mul_zero]
    exact le_antisymm ((Backward.mass_cons_le h hij hw hw hP).trans_eq (by rw [hm, mul_zero]))
      (Backward.mass_nonneg h hij hw (Multiset.forall_mem_cons.mpr ⟨hw,hP⟩))
  · exact (div_mul_cancel₀ _ hm).symm

theorem sample_nonneg (hf : 0 ≤ f) : 0 ≤ sample R L f :=
  Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr
    (div_nonneg (hf _) (by positivity))

theorem factor_limit (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hr : Chain.IsFree i j ν) (hf : Continuous f)
    (hL : 1 ≤ L) (hs : tsupport f ⊆ ball 0 L) (hf0 : 0 ≤ f) (P : ℕ → Multiset Window)
    (hP : ∀ R, ∀ p ∈ P R, 0 ≤ p) (n : ℕ) (hn : ∀ R, (P R).card = n) :
    Tendsto (fun R => factor i j ν (sample R L f) (P R) / axial i j ν R) atTop (𝓝 (pair f f)) := by
  let w (R : ℕ) := sample R L f
  have ht : Tendsto (fun R => two i j ν (w R) (w R) / axial i j ν R) atTop (𝓝 (pair f f)) :=
    (wave_limit hN h hij hq hf hL hs).congr fun R => by rw [square_wave h hij, two_square]
  have hd := ((deficit_small h hij hr hf hs).const_mul (n : ℝ)).sqrt
  rw [mul_zero, Real.sqrt_zero] at hd
  have he : Tendsto (fun R => factor i j ν (w R) (P R) / axial i j ν R -
      two i j ν (w R) (w R) / axial i j ν R) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun R => ?_) hd
    have hg := Growth.axial_pos h hij R
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hg, ← mul_div_assoc,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hg.le]
    refine div_le_div_of_nonneg_right ?_ hg.le
    have hw : 0 ≤ w R := sample_nonneg hf0
    rw [factor]
    split_ifs with hm
    · rw [sub_self, abs_zero]
      exact Real.sqrt_nonneg _
    · have hp := (Backward.mass_nonneg h hij hw (hP R)).lt_of_ne' hm
      rw [← hn R]
      exact (Graph.State.mass_error h hij hw hw (hP R) hp).2
  simpa using he.add ht

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
