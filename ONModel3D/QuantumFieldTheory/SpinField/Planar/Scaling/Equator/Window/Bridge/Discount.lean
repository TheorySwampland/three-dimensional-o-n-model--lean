module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Free

/-! Normalized avoidance is computed on the original free graphs.
The limsup permits exhaustion without assuming convergence of any
particular walk representation. Endpoint losses sum over the two
bands using only the number of rectangular components. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response_le_twoPoint)
open NonGaussian.Bridge.Prediction (observedSites)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
variable {c : Site} {r m : ℕ} {Λ J S U V : Finset Site} {H : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)}

/-- The mass of walks avoiding the exact record, as a fraction of
the infinite free two-point function, extended by zero off the graph. -/
def miss (μ : ProbabilityMeasure (SpinConfiguration 2)) (S : Finset Site) (x y : Site)
    (Λ : Finset Site) : ℝ :=
  if hx : x ∈ Λ then
    if hy : y ∈ Λ then Channel.fraction (freeGraph betaChi_pos.le Λ) (observedSites Λ S)
      ⟨x,hx⟩ ⟨y,hy⟩ (twoPoint μ (y-x)) else 0
  else 0

theorem miss_at (μ : ProbabilityMeasure (SpinConfiguration 2)) (S : Finset Site) (x y : ↥Λ) :
    miss μ S x.val y.val Λ =
      Channel.fraction (freeGraph betaChi_pos.le Λ) (observedSites Λ S) x y
        (twoPoint μ (y.val-x.val)) := by
  simp [miss]

theorem miss_bounds (hμ : IsFreeBoundaryState betaChi μ) (S : Finset Site)
    (x y : Site) (Λ : Finset Site) : miss μ S x y Λ ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ Λ
  · by_cases hy : y ∈ Λ
    · rw [miss_at μ S (⟨x,hx⟩ : ↥Λ) ⟨y,hy⟩]
      exact Channel.fraction_bounds _ _ _ _ (response_le_twoPoint hμ le_rfl _ _)
    simp [miss, hx, hy]
  simp [miss, hx]

def avoidance (μ : ProbabilityMeasure (SpinConfiguration 2)) (S : Finset Site) (x y : Site) :=
  limsup (miss μ S x y) atTop

theorem escape (hμ : IsFreeBoundaryState betaChi μ) (S : Finset Site) (x y : Site)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ Λ in atTop, miss μ S x y Λ < avoidance μ S x y + δ :=
  eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hd)
    ⟨1, eventually_map.mpr <| Eventually.of_forall fun Λ => (miss_bounds hμ S x y Λ).2⟩

theorem avoidance_bounds (hμ : IsFreeBoundaryState betaChi μ) (S : Finset Site) (x y : Site) :
    avoidance μ S x y ∈ Set.Icc (0:ℝ) 1 := by
  have hu : atTop.IsBoundedUnder (· ≤ ·) (miss μ S x y) :=
    ⟨1, eventually_map.mpr <| Eventually.of_forall fun Λ => (miss_bounds hμ S x y Λ).2⟩
  have hl : atTop.IsBoundedUnder (· ≥ ·) (miss μ S x y) :=
    ⟨0, eventually_map.mpr <| Eventually.of_forall fun Λ => (miss_bounds hμ S x y Λ).1⟩
  refine ⟨le_limsup_of_le hu (fun b hb => ?_), limsup_le_of_le hl.isCoboundedUnder_le
    (Eventually.of_forall fun Λ => (miss_bounds hμ S x y Λ).2)⟩
  obtain ⟨Λ, hΛ⟩ := hb.exists
  exact (miss_bounds hμ S x y Λ).1.trans hΛ

def risk (r : ℕ) (S : Finset Site) (H : ℝ) (F : Site → Site → ℝ) (x y : Site) :=
  H^25 * F x y + 2 * (root r S x * root r S y)^13 / H

theorem risk_sum (hr : 1 ≤ r) (hh : 1 ≤ H)
    (hu : U ⊆ move c (box (2*r))) (hv : V ⊆ move c (box (2*r)))
    {Q : ℝ} (hk : ∃ K : Finset (Site × Site), S = K.biUnion rect ∧ (K.card : ℝ) ≤ Q)
    (F : Site → Site → ℝ) :
    (∑ x ∈ U, ∑ y ∈ V, risk r S H F x y) ≤ H^25 * (∑ x ∈ U, ∑ y ∈ V, F x y)
      + 2 * ((125 + 4500 * Q) * (r:ℝ)^3)^2 / H := by
  obtain ⟨K,rfl,hK⟩ := hk
  let W := fun x => root r (K.biUnion rect) x ^ 13
  let B := (125 + 4500 * Q) * (r:ℝ)^3
  have hw (x) : 0 ≤ W x := pow_nonneg (zero_le_one.trans (root_one hr _ _)) _
  have h (A) (ha : A ⊆ move c (box (2*r))) : (∑ x ∈ A, W x) ≤ B :=
    (root_sum hr ha K).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hK (by norm_num))) (by positivity))
  have hz : 0 ≤ B := (sum_nonneg (s := U) fun x _ => hw x).trans (h U hu)
  have hm : (∑ x ∈ U, W x) * (∑ y ∈ V, W y) ≤ B^2 := by
    rw [sq]
    exact mul_le_mul (h U hu) (h V hv) (sum_nonneg fun y _ => hw y) hz
  simp only [risk,sum_add_distrib,← mul_sum,← sum_div,mul_pow]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (zero_le_one.trans hh))
  rw [sum_mul] at hm
  simpa only [W,B,mul_pow,mul_sum] using hm

theorem site_pair_sum (U V : Finset Site) (F : Site → Site → ℝ) :
    (∑ i : ↥U × Fin 2, ∑ j : ↥V × Fin 2, F i.1.val j.1.val) =
      4 * ∑ x ∈ U, ∑ y ∈ V, F x y := by
  simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum]
  rw [sum_coe_sort U (fun x => ∑ y : ↥V, F x y.val)]
  simp_rw [sum_coe_sort V (F _)]
  ring

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
