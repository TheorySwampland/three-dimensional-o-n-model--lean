module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Bridge

/-! Disintegration at the last vertex of a finite path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stationary
open FixedCenter.Large.Charge (integrable_of_continuous)

variable {m n : ℕ}

theorem integral_snoc {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] (m : ℕ) {F : (Fin (m+1) → X) → ℝ} (hF : Continuous F) :
    (∫ s, F s ∂Measure.pi fun _ : Fin (m+1) => μ) =
      ∫ s, ∫ y, F (Fin.snoc s y) ∂μ ∂Measure.pi fun _ : Fin m => μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => μ) (Fin.last m)).symm
  have he (p : X × (Fin m → X)) :
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => X) (Fin.last m)).symm p =
      Fin.snoc p.2 p.1 := Fin.insertNth_last' p.1 p.2
  rw [← h.integral_comp' F, integral_prod_symm]
  · refine integral_congr_ae (ae_of_all _ fun s => ?_)
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact congrArg F (he (y, s))
  · have hc : Continuous fun p : X × (Fin m → X) => F (Fin.snoc p.2 p.1) :=
      hF.comp (Continuous.finSnoc (A := fun _ : Fin (m+1) => X) continuous_snd continuous_fst)
    refine (integrable_of_continuous (μ.prod (Measure.pi fun _ : Fin m => μ)) hc).congr
      (ae_of_all _ fun p => ?_)
    exact congrArg F (he p).symm

theorem density_snoc (β : ℝ) (s : Fin (m+1) → Layer N L) (y : Layer N L) :
    density β (m+1) (Fin.snoc s y) =
    density β m s * P N L β 1 (s (Fin.last m)) y := by
  unfold density
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_last, Fin.succ_castSucc, Fin.snoc_last, Fin.snoc_castSucc]

theorem path_snoc (β : ℝ) {F : (Fin (m+2) → Layer N L) → ℝ} (hF : Continuous F) :
    path β (m+1) F = path β m (fun s => ∫ y,
      F (Fin.snoc s y) * P N L β 1 (s (Fin.last m)) y ∂law N L β) := by
  unfold path
  refine (integral_snoc (law N L β) _ (hF.mul (continuous_density N L β (m+1)))).trans ?_
  simp only [Pi.mul_apply]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [density_snoc, mul_comm (density _ _ _), mul_assoc]

theorem path_zero (β : ℝ) {F : (Fin 1 → Layer N L) → ℝ} (hF : Continuous F) :
    path β 0 F = ∫ y, F (fun _ => y) ∂law N L β := by
  unfold path
  refine (integral_snoc (law N L β) _ (hF.mul (continuous_density N L β 0))).trans ?_
  simp only [Pi.mul_apply]
  simp [density, Fin.snoc_zero]

theorem path_one (N L : ℕ+) (β : ℝ) (m : ℕ) :
    path (N := N) (L := L) β m (fun _ => 1) = 1 := by
  induction m with
  | zero => simp [path_zero β continuous_const]
  | succ m ih =>
    rw [path_snoc β continuous_const]
    simp only [one_mul, integral_P N L β Nat.one_pos]
    exact ih

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
