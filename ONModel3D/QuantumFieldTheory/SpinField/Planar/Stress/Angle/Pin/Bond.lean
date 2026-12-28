module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Definition
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Model
public import ONModel3D.StatisticalMechanics.FixedCenter.Pin

/-! Each internal nearest-neighbour bond is counted once in the exchange energy.
A bond to a pinned neighbour contributes one longitudinal field, regardless of
which endpoint was pinned. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle.Pin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open XY.Current (internalBonds mem_internal)
open StatisticalMechanics.LayerBridge.Capacity (exchange)
open StatisticalMechanics.FixedCenter (poleSpin poleSpin_apply)
open StatisticalMechanics.LeeYang (projection)
open scoped InnerProductSpace

variable {D K : Finset Site}

/-- Weight in the positive coordinate directions only. -/
def rate (x y : Site) : ℝ :=
  ∑ i : Fin 3, if x + Pi.single i 1 = y then betaChi else 0

private theorem sum_internal (D : Finset Site) (f : Site → Site → ℝ) :
    (∑ e ∈ internalBonds D, betaChi * f e.1 (target e)) =
      ∑ x ∈ D, ∑ y ∈ D, rate x y * f x y := by
  have h : internalBonds D =
      (D ×ˢ (Finset.univ : Finset (Fin 3))).filter (fun e => target e ∈ D) := by
    ext e
    simp [mem_internal]
  rw [h, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [rate, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm (s := D)]
  simp only [Finset.sum_ite_eq, target]
  rfl

theorem exchange_eq (D : Finset Site) (σ : Site → Spin 2) :
    exchange (start D) (stop D) (fun _ => betaChi) (fun x => σ x.val) =
      ∑ x ∈ D, ∑ y ∈ D, rate x y * ⟪(σ x).val, (σ y).val⟫_ℝ := by
  refine Eq.trans ?_ (sum_internal D (fun x y => ⟪(σ x).val, (σ y).val⟫_ℝ))
  exact Finset.sum_coe_sort _ (fun e => betaChi * ⟪(σ e.1).val, (σ (target e)).val⟫_ℝ)

theorem boundary_eq (D K : Finset Site) (x : ↥K) :
    boundary D K x = ∑ y ∈ D \ K, (rate x.val y + rate y x.val) := by
  simp only [boundary, rate, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm (s := D \ K)]
    simp only [Finset.sum_ite_eq]
  · rw [Finset.sum_comm (s := D \ K)]
    simp only [← eq_sub_iff_add_eq, Finset.sum_ite_eq']

private theorem split_sum (h : K ⊆ D) (g : Site → Site → ℝ) :
    (∑ x ∈ D, ∑ y ∈ D, g x y) =
      (∑ x ∈ K, ∑ y ∈ K, g x y) +
        (∑ x ∈ K, ∑ y ∈ D \ K, (g x y + g y x)) +
          ∑ x ∈ D \ K, ∑ y ∈ D \ K, g x y := by
  have hs (f : Site → ℝ) : (∑ x ∈ D, f x) = (∑ x ∈ K, f x) + ∑ x ∈ D \ K, f x := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]
  simp only [hs, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := D \ K) (t := K)]
  simp only [add_assoc]

private theorem inner_pole (s : Spin 2) :
    ⟪(poleSpin (N := 2) 0).val, s.val⟫_ℝ = s.val 0 :=
  Length.inner_pole 0 _

/-- The pinned bonds yield the full induced field plus the exchange among
pinned sites, which is independent of the remaining spins. -/
theorem exchange_split (h : K ⊆ D) (σ : Site → Spin 2)
    (hp : ∀ y ∈ D \ K, σ y = poleSpin 0) :
    exchange (start D) (stop D) (fun _ => betaChi) (fun x => σ x.val) =
      exchange (start K) (stop K) (fun _ => betaChi) (fun x => σ x.val) +
        projection (boundary D K) 0 (fun x => σ x.val) +
          ∑ x ∈ D \ K, ∑ y ∈ D \ K, rate x y := by
  rw [exchange_eq, exchange_eq, split_sum h]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · rw [← Finset.sum_coe_sort K, projection]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [boundary_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hp y hy, ← real_inner_comm (σ x.val).val, inner_pole, add_mul]
  · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    rw [hp x hx, hp y hy, inner_pole, poleSpin_apply, mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle.Pin
end
