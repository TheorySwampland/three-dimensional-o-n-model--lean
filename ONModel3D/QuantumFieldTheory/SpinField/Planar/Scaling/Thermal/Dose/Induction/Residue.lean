module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction.Cell

/-! The residual factor in the equation for a purely thermal cumulant.
All its components are strictly smaller than the current order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction

open Cumulant Forest Finset MeasureTheory Prediction Stress.Fixed NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I] {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {T : ℕ → ℝ} {M R K k m : ℕ} {a H U D C c B η : ℝ}
  {x : I → LatticeBond} {r : I → ℝ} {g : I → I}

def rest (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R K : ℕ)
    (x : I → LatticeBond) (g : I → I) (s : Finset I) : ℝ :=
  ∫ σ, ∏ A ∈ leftover g s, corrected ν T M R K x A σ ∂ν.toMeasure

theorem residue [Nonempty I] (hν : IsFreeBoundaryState betaChi ν)
    (hR : 0 < R) (ha : 0 ≤ a) (hc : 0 < c)
    (hw : ∀ l ≥ k, Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) c)
    (hC : 1 ≤ C) (hcH : c*H ≤ C) (hU : U ≤ C)
    (hl : Local ν T M R K k a H) (hu : Single ν T M R K a U)
    (hk : 0 < k) (hB : 1 ≤ B) (hb : 64 * (k : ℝ) ≤ B) (hη : 0 < η)
    (hd : Diameter x D) (hm : 0 < m) (hmK : m ≤ K) (hi : Fintype.card I = m+1)
    (hr : Near D m x r) (hs : Separated m B η x r g) (s : Finset I) :
    ∃ t : Finset I → Cumulant.Tree I, (∀ A ∈ leftover g s, (t A).Fits A) ∧
      |rest ν T M R K x g s| ≤ ∏ A ∈ leftover g s, payment R a D (fee k η a C) x (t A) A := by
  let F := fun A : Cell g s => observe (x (pivot A)).1 (corrected ν T M R K x A.val)
  let W := fun A : Finset I => fun t : Cumulant.Tree I => payment R a D (fee k η a C) x t A
  have hp (A : Cell g s) := cell hR ha hc hC hcH hU hl hu hk hb hη hd hm hi hr
    ((cell_card hs A).trans hmK) (pivot_mem A)
  dsimp only at hp
  choose u ht ha' hi' using hp
  let t := fun A : Finset I =>
    if h : A ∈ leftover g s then u ⟨A,h⟩ else Classical.arbitrary (Cumulant.Tree I)
  have he (A : Cell g s) : t A = u A := dite_eq_left A.property
  have hF (A : Cell g s) : IsBoundedObservable (F A) :=
    (IsBoundedObservable.of_continuous (continuous_corrected ..)).translate _
  have hp' := Prediction.product (I := Cell g s) (F := F) (Y := fun A => W A.val (u A))
    hν hc (fun _ h => hw _ (mem_filter.mp h).2) (clear s hk hB hs) hF
    (fun A => thermal_shell (pivot_mem A) hk hb)
    (fun _ => mul_nonneg (pow_nonneg (fee_pos k η a (zero_lt_one.trans_le hC)).le _)
      (branch_pos ..).le)
    (fun A h => ha' A (mem_filter.mp h).2)
    (fun A h => hi' A (lt_of_not_ge fun j => h (mem_filter.mpr ⟨mem_univ _,j⟩)))
  refine ⟨t,fun A hA => ?_,?_⟩
  · rw [show t A = u ⟨A,hA⟩ from he ⟨A,hA⟩]
    exact ht _
  · simp only [F,observe_shift] at hp'
    unfold rest
    simp_rw [← prod_coe_sort (leftover g s),he]
    exact hp'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Induction
end
