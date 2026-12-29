module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Expand

/-! The vacuum correction of a multicolour word. A physical
separation of the magnetic labels permits their colours to be
chosen independently on the residual parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Thermal.Dose.Forest
open scoped Topology

open Finset
open Thermal.Dose.Cumulant (block corrected Choice Valid choices mem_choices leftover
  residual within_leftover expand wick_restrict)
open Thermal.Dose.Transport (cluster continuous_cluster consumed)
open Thermal.Dose.Prediction (leg over_groups)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition (Within)

variable {I : Type} [Fintype I] [DecidableEq I]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ} {M R K : ℕ}
    {x : I → LatticeBond} {g : I → I} {q : I → Prop} [DecidablePred q]
    {c : I → Fin 2} {j : Finset I → Fin 2}

def colour (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R K : ℕ) (x : I → LatticeBond) (q : I → Prop) [DecidablePred q]
    (c : I → Fin 2) (A : Finset I) (σ : SpinConfiguration 2) : ℝ :=
  corrected ν T M R K x (A.filter q) σ *
    ∏ i ∈ A, if q i then 1 else leg ν R true (c i) (x i) σ

omit [Fintype I] [DecidableEq I] [DecidablePred q] in
theorem select_colour (hg : ∀ i l, ¬q i → ¬q l → g i = g l → i = l) (c : I → Fin 2) :
    ∃ j : Finset I → Fin 2, ∀ A, Within g A → ∀ i ∈ A, ¬q i → j A = c i := by
  have hh (A : Finset I) : ∃ t : Fin 2, Within g A → ∀ i ∈ A, ¬q i → t = c i := by
    by_cases hx : ∃ i ∈ A, ¬q i
    · obtain ⟨i,hi,hn⟩ := hx
      exact ⟨c i,fun ha l hl hm => congrArg c (hg i l hn hm (ha i hi l hl))⟩
    exact ⟨0,fun _ i hi hn => (hx ⟨i,hi,hn⟩).elim⟩
  choose j hj using hh
  exact ⟨j,hj⟩

private theorem regroup {p : Choice I} (h : Valid g q K p)
    (hj : ∀ A, Within g A → ∀ i ∈ A, ¬q i → j A = c i) (σ : SpinConfiguration 2) :
    (∏ A ∈ leftover g p.1, cluster ν T M R K x q true (j A) A σ) =
      (∏ l, corrected ν T M R K x ((residual g p.1 l).filter q) σ) *
      ∏ i, if q i then 1 else leg ν R true (c i) (x i) σ := by
  have he : colour ν T M R K x q c ∅ σ = 1 := by
    open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition in
      simp [colour,corrected,wick,Series.mul_empty,power]
  refine Eq.trans (prod_congr rfl (fun A hA =>
    show cluster ν T M R K x q true (j A) A σ = colour ν T M R K x q c A σ from ?_)) ?_
  · unfold cluster colour
    refine congrArg (_ * ·) (prod_congr rfl fun i hi => ?_)
    by_cases hq : q i
    · rw [ite_eq_left hq,ite_eq_left hq]
    rw [hj A (within_leftover hA) i hi hq]
  rw [over_groups g p.1 (fun A => colour ν T M R K x q c A σ) he]
  simp only [colour,prod_mul_distrib,Dose.Cumulant.residual,prod_fiberwise]
  exact congrArg (_ * ·) (prod_subset (subset_univ p.1ᶜ)
    (fun i _ hi => ite_eq_left (consumed h i (notMem_compl.mp hi))))

theorem expansion (hj : ∀ A, Within g A → ∀ i ∈ A, ¬q i → j A = c i) :
    (∫ σ, colour ν T M R K x q c univ σ ∂ν.toMeasure) =
      ∑ p ∈ choices g q K, (∏ A ∈ p.2.parts, -block ν T M R x A) *
        ∫ σ, ∏ A ∈ leftover g p.1, cluster ν T M R K x q true (j A) A σ ∂ν.toMeasure := by
  have hi (p : Choice I) : Integrable (fun σ => (∏ A ∈ p.2.parts, -block ν T M R x A) *
      ∏ A ∈ leftover g p.1, cluster ν T M R K x q true (j A) A σ) ν.toMeasure :=
    (continuous_const.mul (continuous_finsetProd _ fun _ _ => continuous_cluster ..)
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun p _ => hi p]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have h := expand (block ν T M R x) (fun i => if q i then thermal ν T M R (x i) σ else 1)
    g q K
  simp_rw [wick_restrict] at h
  unfold colour corrected
  rw [h,sum_mul]
  exact sum_congr rfl fun p hp => by
    rw [mul_assoc,regroup (mem_choices.mp hp) hj σ]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Forest
end
