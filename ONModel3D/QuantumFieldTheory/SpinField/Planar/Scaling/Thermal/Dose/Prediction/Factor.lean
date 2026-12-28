module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Local

/-! Bind the shell estimate and the single-variable estimate to the
mixed-radius wall comparison. Each nonempty residual group is assigned
one local tree only after the grouping and positions are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Cumulant Forest Finset MeasureTheory Stress.Fixed NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K k n : ℕ} {B η a C H U : ℝ}
  {x : Label n → LatticeBond} {r : Label n → ℝ} {g : Label n → Label n}

theorem factor (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hc : ∀ m ≥ k, Cost betaChi (box (4*m)) (box m) (cubeWall (4*m)) C)
    (hR : 0 < R) (ha : 0 ≤ a) (hH : 0 ≤ H) (hU : 0 ≤ U)
    (hl : Local ν T M R K k a H) (hu : Single ν T M R K a U)
    (hk : 0 < k) (hB : 1 ≤ B) (hb : 64 * (k:ℝ) ≤ B) (hη : 0 < η)
    (hr : Near R K x r) (hs : Separated K B η x r g) (s : Finset (Label n))
    (flag : Bool) (j : Fin 2) :
    ∃ t : Finset (Label n) → Cumulant.Tree (Label n),
      (∀ A ∈ leftover g s, (t A).Fits A) ∧
      |∫ σ, ∏ A ∈ leftover g s, group ν T M R K x flag j A σ ∂ν.toMeasure| ≤
        ∏ A ∈ leftover g s, (cost k η a C H U)^A.card * branch R a x r (t A) A := by
  let E := activeSet k B η x r g s
  let F := fun A : Cell g s =>
    observe (x (pivot A)).1 (group ν T M R K x flag j A.val)
  let m := fun A : Cell g s => radius B η x r A.val
  let W := fun A : Finset (Label n) => fun t : Cumulant.Tree (Label n) =>
    (cost k η a C H U)^A.card * branch R a x r t A
  have hp (A : Cell g s) :
      ∃ t : Cumulant.Tree (Label n), t.Fits A.val ∧
      (A ∈ E → C * prediction (F A) (m A) ≤ W A.val t) ∧
      (A ∉ E → ∀ σ, |F A σ| ≤ W A.val t) := by
    by_cases he : A ∈ E
    · obtain ⟨t,ht,h⟩ := hl.active_bound hR ha hC hH U hr hk hb hη (cell_card hs A)
        (pivot_mem A) (mem_filter.mp he).2 flag j
      exact ⟨t,ht,fun _ => h,fun h => (h he).elim⟩
    · have hlt : m A < k := lt_of_not_ge fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)
      obtain ⟨t,ht,h⟩ := hu.small_bound hR ha hU C H hr hk hb hη (pivot_mem A) hlt flag j
      exact ⟨t,ht,fun h => (he h).elim,fun _ => h⟩
  choose u hu ha hi using hp
  let t := fun A : Finset (Label n) =>
    if h : A ∈ leftover g s then u ⟨A,h⟩ else Classical.arbitrary (Cumulant.Tree (Label n))
  have ht (A : Cell g s) : t A = u A := dite_eq_left A.property
  have he := product (I := Cell g s) (F := F) (Y := fun A => W A.val (u A)) hν hC
    (fun _ h => hc _ (mem_filter.mp h).2) (clear s hk hB hs)
    (fun _ => observe_bounded ..)
    (fun A => observe_shell flag j (pivot_mem A) hk hb)
    (fun _ => mul_nonneg (pow_nonneg (cost_pos ..).le _) (branch_pos ..).le) ha hi
  refine ⟨t,fun A hA => ?_,?_⟩
  · rw [show t A = u ⟨A,hA⟩ from ht ⟨A,hA⟩]
    exact hu _
  · simp only [F,observe_shift] at he
    simp_rw [← prod_coe_sort (leftover g s),ht]
    exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
end
