module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Density

/-! Finite-window bridge measures and their continuous densities. -/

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

def bridge (β : ℝ) (m k : ℕ) (F : (Fin (m+1) → Layer N L) → ℝ) :=
  path β m (fun s => F s * P N L β k (s (Fin.last m)) (s 0))

theorem continuous_chain {X : Type} [TopologicalSpace X] {K : X × X → ℝ}
    (hK : Continuous K) (m : ℕ) :
    Continuous fun s : Fin (m+1) → X => ∏ i : Fin m, K (s i.castSucc,s i.succ) := by
  exact continuous_finsetProd (f := fun i : Fin m => fun s : Fin (m+1) → X =>
    K (s i.castSucc,s i.succ)) Finset.univ fun i _ => hK.comp
      ((continuous_apply i.castSucc).prodMk (continuous_apply i.succ))

theorem continuous_density (N L : ℕ+) (β : ℝ) (m : ℕ) :
    Continuous (density (N := N) (L := L) β m) :=
  continuous_chain (continuous_P N L β 1) m

theorem density_nonneg (β : ℝ) (m : ℕ) (s : Fin (m+1) → Layer N L) :
    0 ≤ density β m s :=
  Finset.prod_nonneg fun _ _ => (P_pos _ _ _ _).le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
