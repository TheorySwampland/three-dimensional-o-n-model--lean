module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Grid
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exhaust the two lattice records in a fixed spin law. The bound
for the full variation passes to the infinite records with its
original constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Recovery.Cell (information information_eq information_le)
open Recovery.Separation.Transfer (Square)
open Selection.Letter.Packet.Field.Plane.Vertex
  (ProbabilityRow predictedRow predicted_simplex rowDistance)
open scoped ENNReal Topology

local notation "Ω" => SpinConfiguration 2

private def siteFiltration (T : Set Site) : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
  ⟨fun n => information (T ∩ (box n : Set Site)),
    fun n m hnm => by
      change information (T ∩ (box n : Set Site)) ≤ information (T ∩ (box m : Set Site))
      rw [information_eq,information_eq]
      exact CenterPlane.observed_mono
        (Set.inter_subset_inter_right T
          (show (box n : Set Site) ⊆ box m from
            (monotone_nat_of_le_succ Pressure.box_succ) hnm)),
    fun _ => information_le _⟩

private theorem siteFiltration_sup (T : Set Site) :
    (⨆ n, siteFiltration T n) = information T := by
  change (⨆ n, information (T ∩ (box n : Set Site))) = information T
  simpa only [information_eq] using CenterPlane.iSup_observed 2 T

private theorem predictor_tendsto {ι : Type*} [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Ω → ι → ℝ) (T : Set Site) (i : ι) :
    ∀ᵐ σ ∂μ, Tendsto
      (fun n => predictedRow μ (information (T ∩ (box n : Set Site))) A σ i) atTop
      (𝓝 (predictedRow μ (information T) A σ i)) := by
  have h := tendsto_ae_condExp (μ := μ) (ℱ := siteFiltration T) (fun σ => A σ i)
  rw [siteFiltration_sup] at h
  exact h

private theorem predicted_distance_mem {ι : Type*} [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → ι → ℝ}
    (ha : ∀ᵐ σ ∂μ, ProbabilityRow (A σ))
    (hm : ∀ i, AEStronglyMeasurable (fun σ => A σ i) μ) (U V : Set Site) :
    MemLp (fun σ => rowDistance (predictedRow μ (information U) A σ)
      (predictedRow μ (information V) A σ)) 2 μ ∧
    ∀ᵐ σ ∂μ, ‖rowDistance (predictedRow μ (information U) A σ)
      (predictedRow μ (information V) A σ)‖ ≤ 2 := by
  let B := predictedRow μ (information U) A
  let C := predictedRow μ (information V) A
  have hb := predicted_simplex (information_le U) ha hm
  have hc := predicted_simplex (information_le V) ha hm
  have hmeas (T : Set Site) (i : ι) :
      AEStronglyMeasurable (fun σ => predictedRow μ (information T) A σ i) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.mono (information_le T)
  have h : ∀ᵐ σ ∂μ, ‖rowDistance (B σ) (C σ)‖ ≤ 2 := by
    filter_upwards [hb,hc] with σ hB hC
    change ProbabilityRow (B σ) at hB
    change ProbabilityRow (C σ) at hC
    unfold rowDistance
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    calc
      _ ≤ ∑ i, (B σ i+C σ i) :=
        Finset.sum_le_sum fun i _ => by
          simpa only [abs_of_nonneg (hB.1 i),abs_of_nonneg (hC.1 i)] using abs_sub (B σ i) (C σ i)
      _ = 2 := by rw [Finset.sum_add_distrib,hB.2,hC.2]; norm_num
  refine ⟨MemLp.of_bound ?_ 2 h,h⟩
  unfold rowDistance
  apply Finset.aestronglyMeasurable_fun_sum
  intro i _
  simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((hmeas U i).sub (hmeas V i)).norm

theorem tendsto_record_distance {ι : Type*} [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → ι → ℝ}
    (ha : ∀ᵐ σ ∂μ, ProbabilityRow (A σ))
    (hm : ∀ i, AEStronglyMeasurable (fun σ => A σ i) μ) (U V : Set Site) :
    Tendsto (fun n => lpNorm (fun σ =>
      rowDistance (predictedRow μ (information (U ∩ (box n : Set Site))) A σ)
        (predictedRow μ (information (V ∩ (box n : Set Site))) A σ)) 2 μ)
      atTop (𝓝 (lpNorm (fun σ =>
        rowDistance (predictedRow μ (information U) A σ)
          (predictedRow μ (information V) A σ)) 2 μ)) := by
  let B n := predictedRow μ (information (U ∩ (box n : Set Site))) A
  let C n := predictedRow μ (information (V ∩ (box n : Set Site))) A
  let b := predictedRow μ (information U) A
  let c := predictedRow μ (information V) A
  let D n σ := rowDistance (B n σ) (C n σ)
  let d σ := rowDistance (b σ) (c σ)
  have hd := predicted_distance_mem ha hm U V
  have hD n := predicted_distance_mem ha hm (U ∩ (box n : Set Site)) (V ∩ (box n : Set Site))
  have hpoint : ∀ᵐ σ ∂μ, Tendsto (fun n => D n σ) atTop (𝓝 (d σ)) := by
    filter_upwards [ae_all_iff.mpr (predictor_tendsto A U),
      ae_all_iff.mpr (predictor_tendsto A V)] with σ hU hV
    exact tendsto_finsetSum Finset.univ (fun i _ => ((hU i).sub (hV i)).abs)
  have hs : Square μ D d := by
    refine ⟨hd.1,fun n => (hD n).1,?_⟩
    have ht := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n σ => (D n σ-d σ)^2) (f := fun _ => 0)
      (fun _ => ((2:ℝ)+2)^2) (fun n => ((hD n).1.aestronglyMeasurable.sub hd.1.aestronglyMeasurable).pow 2)
      (integrable_const _) (fun n => ?_) (hpoint.mono fun σ hσ => by simpa using (hσ.sub (tendsto_const_nhds (x := d σ))).pow 2)
    · simpa only [integral_zero] using ht
    · filter_upwards [(hD n).2,hd.2] with σ hn hw
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le (D n σ) (d σ)).trans (add_le_add hn hw)) 2
  have h := square_tendsto hs (fun n => (hD n).1.coeFn_toLp) hd.1.coeFn_toLp
  simpa only [Lp.norm_toLp,toReal_eLpNorm] using h.norm

theorem exhaust_record_bound {ι : Type*} [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : Ω → ι → ℝ}
    (ha : ∀ᵐ σ ∂μ, ProbabilityRow (A σ))
    (hm : ∀ i, AEStronglyMeasurable (fun σ => A σ i) μ) {U V : Set Site} {R : ℝ}
    (hR : ∀ᶠ n in atTop, lpNorm (fun σ =>
      rowDistance (predictedRow μ (information (U ∩ (box n : Set Site))) A σ)
        (predictedRow μ (information (V ∩ (box n : Set Site))) A σ)) 2 μ ≤ R) :
    lpNorm (fun σ => rowDistance (predictedRow μ (information U) A σ)
      (predictedRow μ (information V) A σ)) 2 μ ≤ R :=
  le_of_tendsto (tendsto_record_distance ha hm U V) hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
