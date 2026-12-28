module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Dose.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-!
# Field contributions inside a translated cube
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

variable {Ω : Finset Site}

open LayerBridge.Twist (graphWeight)
open NonGaussian.Threshold (twoPoint_nonneg)

variable {D : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {L : ↥(incidentBonds Ω) → ℝ} {H : Site → ℝ} {a : ℝ} {s : ℕ}

/-- The field after all sources inside the cube have been removed. -/
def outside (D : Finset Site) (H : Site → ℝ) (x : Site) : ℝ :=
  if x ∈ D then 0 else H x

theorem outside_nonneg (D : Finset Site) (hH : 0 ≤ H) : 0 ≤ outside D H :=
  fun x => ite_nonneg le_rfl (hH x)

theorem outside_le (D : Finset Site) (hH : 0 ≤ H) : outside D H ≤ H :=
  fun x => by unfold outside; split; exact hH x; exact le_rfl

theorem region_sum (Ω D : Finset Site) (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ y ∈ region Ω D, f y.val) ≤ ∑ x ∈ D, f x := by
  have hm : (region Ω D).image Subtype.val ⊆ D := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact mem_region.mp hy
  have hi : Set.InjOn Subtype.val (region Ω D : Set ↥Ω) := Subtype.val_injective.injOn
  rw [← Finset.sum_image hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg hm fun x _ _ => hf x

theorem pair_sum (hν : IsFreeBoundaryState betaChi ν) (x : Site) (Ω : Finset Site) (s : ℕ) :
    (∑ y ∈ region Ω (move x (box s)), twoPoint ν (y.val - x)) ≤ boxSum ν s := by
  refine (region_sum Ω _ (fun y => twoPoint ν (y-x)) (fun _ => twoPoint_nonneg hν _)).trans_eq ?_
  rw [move, Finset.sum_map]
  refine Finset.sum_congr rfl fun y _ => ?_
  change twoPoint ν (x+y-x) = _
  rw [add_sub_cancel_left]

theorem split (hν : IsFreeBoundaryState betaChi ν) (o : ↥Ω)
    (hL : 0 ≤ L) (hle : L ≤ XY.freeCoupling betaChi Ω Ω) (hH : 0 ≤ H)
    (i : ↥Ω) (ha : 0 ≤ a) (h : ∀ x ∈ move i.val (box s), H x ≤ a) :
    let W := graphWeight (first o) (last o) L
    m W H i ≤ m W (outside (move i.val (box s)) H) i + a * boxSum ν s := by
  intro W
  let D := move i.val (box s)
  let G := outside D H
  dsimp only [W]
  rw [ward, ward]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pair_sum hν i.val Ω s) ha))
  rw [region, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j.val ∈ D
  · rw [ite_eq_left hj, outside, ite_eq_left hj, zero_mul, zero_add]
    exact mul_le_mul (h _ hj) (K_le_free hν o hL hle hH i j) (K_nonneg _ _ hL H i j) ha
  · rw [ite_eq_right hj, add_zero]
    have he : G j.val = H j.val := ite_eq_right hj
    change _ ≤ G j.val * K W G i j
    rw [he]
    exact mul_le_mul_of_nonneg_left (K_anti _ _ hL (outside_nonneg D hH)
      (outside_le D hH) i j) (hH _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Dose
end
