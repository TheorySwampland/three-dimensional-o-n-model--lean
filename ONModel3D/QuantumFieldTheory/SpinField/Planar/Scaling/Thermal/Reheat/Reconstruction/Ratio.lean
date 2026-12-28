module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Regular
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! A nonzero probe fixes the change from a moving physical unit to the
box unit on a subsequence. The nondegeneracy of the extracted box law
makes the multiplier strictly positive, independently of any growth
estimate on susceptibility. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Length (Band input)
open scoped Topology

namespace Reconstruction

def weight (β : Band) := varianceUnit _ (input β).positive.twoPoint_nonneg

def sample (β : Band) (a : Spacing) :=
  (XY.freeState β).map (latticeField (weight β) a)

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}

theorem law_sample (hS : IsRawField S) (β : Band) (A : Spacing) :
    law (XY.freeState β) S (weight β) A = sample β A := by
  unfold sample
  rw [← (lattice_scaled hS (weight β)).eq_latticeField]
  rfl

private theorem probe (hS : IsRawField S) {w : ℕ → Spacing → Spacing}
    (hl : HasFieldLimit atTop (fun j => law (XY.freeState (b j)) S (w j) (a j)) P)
    (p : RealTest) :
    Tendsto (fun j => (w j (a j)).val * probeNorm (XY.freeState (b j)) S p (a j)) atTop
      (𝓝 (Real.sqrt (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂P.toMeasure))) := by
  have ht := (hl.2 2 (fun _ => componentTest 0 p)).2.2
  simp only [mixedMoment, Fin.prod_const] at ht
  exact ht.sqrt.congr fun j => by
    rw [second_law _ hS]
    exact Real.sqrt_sq (mul_nonneg (w j (a j)).property.le (Real.sqrt_nonneg _))

theorem box_ratio (hS : IsRawField S) (ha : Vanishing a)
    (hl : HasFieldLimit atTop (fun j => law (XY.freeState (b j)) S (fun _ => z j) (a j)) P)
    {p : RealTest} (hp : p ≠ 0) (hv : 0 < ∫ ω, (ω (componentTest 0 p)) ^ 2 ∂P.toMeasure) :
    ∃ (k : ℕ → ℕ) (r : ℝ), StrictMono k ∧ 0 < r ∧
      Tendsto (fun j => (weight (b (k j)) (a (k j))).val / (z (k j)).val) atTop (𝓝 r) ∧
      HasFieldLimit atTop (fun j => sample (b (k j)) (a (k j)))
        (P.map (fun ω => r • ω)) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨k,Q,hk,hQ⟩ := box_subseq hS (fun j => input (b j)) a
  have hq := (lower_of_box hS (ha.subseq hk) hQ (D := 1) one_pos
    (Eventually.of_forall fun j => ⟨input (b (k j)), by rw [one_mul]⟩)).nondegenerate
  have hp' := Real.sqrt_pos.mpr hv
  have hq' := Real.sqrt_pos.mpr (hq.2 0 p hp)
  have ht := (probe hS hl p).comp hk.tendsto_atTop
  have hr := (probe hS (b := b ∘ k) (a := a ∘ k) hQ p).div ht hp'.ne'
  let r := Real.sqrt (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂Q.toMeasure) /
    Real.sqrt (∫ ω, (ω (componentTest 0 p)) ^ 2 ∂P.toMeasure)
  have hr' : Tendsto (fun j => (weight (b (k j)) (a (k j))).val / (z (k j)).val)
      atTop (𝓝 r) := by
    refine hr.congr' ?_
    filter_upwards [ht.eventually (lt_mem_nhds hp')] with i hi
    exact mul_div_mul_right _ _ (right_ne_zero_of_mul hi.ne')
  have he : Q = P.map (fun ω => r • ω) := by
    refine tendsto_nhds_unique_of_eventuallyEq hQ.1
      (tendsto_map_smul (hl.1.comp hk.tendsto_atTop) hr') (Eventually.of_forall fun j => ?_)
    exact law_change (XY.freeState (b (k j))) hS (fun _ => z (k j))
      (weight (b (k j))) (a (k j))
  refine ⟨k,r,hk,div_pos hq' hp',hr',?_⟩
  rw [← he]
  simp only [← law_sample hS]
  exact hQ

end Reconstruction

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}

theorem Realization.boxRatio (h : Realization S b a z P) (hS : IsRawField S) :
    ∃ (k : ℕ → ℕ) (r : ℝ), StrictMono k ∧ 0 < r ∧
      Tendsto (fun j => (Reconstruction.weight (b (k j)) (a (k j))).val / (z (k j)).val)
        atTop (𝓝 r) ∧
      HasFieldLimit atTop (fun j => Reconstruction.sample (b (k j)) (a (k j)))
        (P.map (fun ω => r • ω)) :=
  Reconstruction.box_ratio hS h.fine h.field plateau_ne_zero
    ((h.nondegenerate hS).2 0 plateau plateau_ne_zero)

theorem Realization.regularLaw (h : Realization S b a z P) (hS : IsRawField S) :
    FirstZero.RegularLaw P :=
  FirstZero.RegularLaw.of_limit (fun j =>
    Length.Newton.Reconstruction.law_regular (Length.Return.Active.band (b j))
      hS (fun _ => z j) (a j)) h.field

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
