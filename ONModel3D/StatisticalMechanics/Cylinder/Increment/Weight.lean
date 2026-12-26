module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Snoc
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Stream.Kernel

/-! Vacuum transform around the periodic chain. Each wave appears twice. -/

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

theorem integral_product {ι : Type} [Fintype ι] (β : ℝ) (F : (ι → Layer N L) → ℝ) :
    (∫ s, F s ∂Measure.pi fun _ : ι => law N L β) =
      ∫ s, F s * (∏ i, Stationary.wave N L β (s i) ^ 2)
        ∂Measure.pi fun _ : ι => Vacuum.law N L := by
  have h := (Stationary.wave N L β).continuous.pow 2
  rw [FixedCenter.Four.Stream.pi_density (ν := Vacuum.law N L) (M := fun _ : ι => law N L β)
    (d := fun _ : ι => fun s => Stationary.wave N L β s ^ 2)
    (fun _ => h.measurable) (fun _ _ => sq_nonneg _) (fun _ => rfl)]
  refine Periodic.density_integral _ ?_ (fun _ => Finset.prod_nonneg fun _ _ => sq_nonneg _) _
  exact Finset.measurable_prod _ fun i _ => h.measurable.comp (measurable_pi_apply i)

theorem kernel_one (β : ℝ) (x y : Layer N L) :
    kernel β x y = P N L β 1 x y *
      (Vacuum.lead N L β * Stationary.wave N L β x * Stationary.wave N L β y) := by
  have h := P_eq β 1 x y
  rw [pow_one] at h
  exact h.symm

theorem ring_weight (β : ℝ) (s : Fin (n+1) → Layer N L) :
    (∏ i, kernel β (s i) (s (i+1))) =
      Vacuum.lead N L β ^ (n+1) *
      (P N L β 1 (s (Fin.last n)) (s 0) * density β n s *
       ∏ i, Stationary.wave N L β (s i) ^ 2) := by
  have hs : (∏ i, Stationary.wave N L β (s (i+1))) =
      ∏ i, Stationary.wave N L β (s i) :=
    Equiv.prod_comp (Equiv.addRight 1) (fun i => Stationary.wave N L β (s i))
  simp only [kernel_one,Finset.prod_mul_distrib,hs,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Finset.prod_pow]
  rw [Fin.prod_univ_castSucc (fun i => P N L β 1 (s i) (s (i+1)))]
  simp only [Fin.last_add_one, Fin.coeSucc_eq_succ, density, pow_two]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
