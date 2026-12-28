module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Small.Square

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

namespace Insertion.Small

open Wick WardFlux


/-! Integrating a magnetically ordered product over arbitrary boxes.
The coordinate moved to the final position does not need a power estimate. -/

open Finset

variable {n : ℕ} {Δ : ℝ} {i : Fin n}
  {L : Fin n → Set (Point 2)} {d : Fin n → ℝ}

theorem reorder (Δ : ℝ) (e : Equiv.Perm (Fin n)) (y : Config 2 n) :
    magneticWeight Δ e y = magneticWeight Δ 1 (y ∘ e.symm) := by
  unfold magneticWeight
  rw [← Equiv.prod_comp e.symm (magneticVertex Δ e y)]
  refine prod_congr rfl fun i _ => ?_
  simp only [vertex_sum, Function.comp_apply, Equiv.apply_symm_apply,
    Equiv.Perm.one_apply]
  rw [← Equiv.sum_comp e.symm (fun j =>
    if i < e j then radius (y (e.symm i) - y j) ^ (-2 * Δ) else 0)]
  simp only [Equiv.apply_symm_apply]
  rfl

private theorem integral_reorder (Δ : ℝ) (e : Equiv.Perm (Fin n))
    (L : Fin n → Set (Point 2)) :
    (∫ y in Set.univ.pi L, magneticWeight Δ e y) =
    ∫ y in Set.univ.pi (L ∘ e.symm), magneticWeight Δ 1 y := by
  let ρ := fun i => (volume : Measure (Point 2)).restrict (L (e.symm i))
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Point 2) e
  have he (y : Config 2 n) : E y = y ∘ e.symm := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin n => Point 2) e y i

  have hm : MeasurePreserving E (volume.restrict (Set.univ.pi L))
      (volume.restrict (Set.univ.pi (L ∘ e.symm))) := by
    have hπ (U : Fin n → Set (Point 2)) :
        (volume : Measure (Config 2 n)).restrict (Set.univ.pi U) =
          Measure.pi (fun i => (volume : Measure (Point 2)).restrict (U i)) :=
      Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure (Point 2))) U
    rw [hπ L, hπ (L ∘ e.symm)]
    have ht := measurePreserving_piCongrLeft (α := fun _ : Fin n => Point 2) ρ e
    simpa only [ρ, Equiv.symm_apply_apply, Function.comp_def] using ht
  rw [← hm.integral_comp' (magneticWeight Δ 1)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [he]
  exact reorder Δ e y

def expense (Δ : ℝ) (i : Fin n) (d : Fin n → ℝ) (L : Fin n → Set (Point 2))
    (k : Fin n) : ℝ :=
  if k = i then volume.real (L k) else ((n:ℝ)+2) * rowCost Δ (d k) (L k)

theorem expense_nonneg (hΔ : 0 < Δ) (hu : Δ < 3/2)
    (hL : ∀ k, volume (L k) ≠ ⊤) (hd : ∀ k, 0 < d k) (k : Fin n) :
    0 ≤ expense Δ i d L k := by
  unfold expense
  split
  · exact measureReal_nonneg
  exact mul_nonneg (by positivity) (rowControl hΔ hu (hL k) (hd k)).nonneg

theorem expense_product (hΔ : 0 < Δ) (hu : Δ < 3/2)
    (hL : ∀ k, volume (L k) ≠ ⊤) (hd : ∀ k, 0 < d k)
    {e : Equiv.Perm (Fin n)} (he : Last e i) :
    (∫ y in Set.univ.pi L, magneticWeight Δ e y) ≤ ∏ k, expense Δ i d L k := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have ha : e i = Fin.last n := by
      have h := he (e.symm (Fin.last n))
      rw [Equiv.apply_symm_apply] at h
      exact le_antisymm (Fin.le_last _) h
    let ρ (k : Fin (n+1)) := (volume : Measure (Point 2)).restrict (L (e.symm k))
    let C (k : Fin (n+1)) := rowCost Δ (d (e.symm k)) (L (e.symm k))
    have : ∀ k, IsFiniteMeasure (ρ k) :=
      fun k => isFiniteMeasure_restrict.mpr (hL _)
    have hb := last_bound (le_refl (n+1)) ρ C
      (fun k => rowControl hΔ hu (hL (e.symm k)) (hd (e.symm k)))
    have hπ : (volume : Measure (Config 2 (n+1))).restrict (Set.univ.pi (L ∘ e.symm)) =
        Measure.pi ρ := Measure.restrict_pi_pi (fun _ : Fin (n+1) => (volume : Measure (Point 2)))
          (L ∘ e.symm)
    rw [integral_reorder, hπ, ← Equiv.prod_comp e.symm (expense Δ i d L)]
    refine hb.trans_eq (prod_congr rfl fun k _ => ?_)
    have hki : e.symm k = i ↔ k = Fin.last n := by
      rw [Equiv.symm_apply_eq, ha]
    simp only [expense, hki, C, ρ, measureReal_def, Measure.restrict_apply_univ]

end Insertion.Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
