module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Two scalar inequalities for the thermal and vector channels of
prediction. The ordinary bounded channel follows from wall comparison.
The factors below retain the true lattice normalizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport

open Cumulant Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open NonGaussian.Threshold (boxDensity_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R m l k : ℕ}
  {a C : ℝ} {F : Observable}

def slack : ℝ := 1 + slidingConstant

theorem one_le_slack : 1 ≤ slack := le_add_of_nonneg_right slidingConstant_pos.le

theorem slack_pos : 0 < slack := zero_lt_one.trans_le one_le_slack

private theorem cutoff {u : ℕ → ℝ} (hp : ∀ n, 0 < n → 0 < u n)
    (h : ∀ l m, 0 < l → l ≤ m → u m ≤ slack * u l)
    (hR : 0 < R) (hl : 0 < l) (hm : l ≤ m) :
    u m / u l * (u (min l R) / u R) ≤ slack * (u (min m R) / u R) := by
  rcases le_total R l with hr | hr
  · rw [min_eq_right hr,min_eq_right (hr.trans hm),div_self (hp _ hR).ne',mul_one,mul_one]
    exact (div_le_iff₀ (hp _ hl)).mpr (h _ _ hl hm)
  · rw [min_eq_left hr,div_mul_div_cancel₀ (hp _ hl).ne',← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h _ _ (lt_min (hl.trans_le hm) hR) (min_le_left ..))
      (hp _ hR).le

theorem hot_outward (hν : IsFreeBoundaryState betaChi ν)
    (hR : 0 < R) (hl : 0 < l) (hm : l ≤ m) :
    Unit.p ν m / Unit.p ν l * hot ν R l ≤ slack * hot ν R m :=
  cutoff (fun _ _ => Unit.p_pos hν _) (fun _ _ _ h => (Unit.p_antitone hν h).trans
    (le_mul_of_one_le_left (Unit.p_nonneg ..) one_le_slack)) hR hl hm

theorem spin_outward (hν : IsFreeBoundaryState betaChi ν)
    (hR : 0 < R) (hl : 0 < l) (hm : l ≤ m) :
    magnet ν m / magnet ν l * spin ν R l ≤ slack * spin ν R m := by
  refine cutoff (fun _ h => magnet_pos hν h) (fun i j hi hj => ?_) hR hl hm
  apply le_of_sq_le_sq _ (mul_pos slack_pos (magnet_pos hν hi)).le
  rw [magnet_sq hν (hi.trans_le hj),mul_pow,magnet_sq hν hi]
  exact (Long.Outward.density_multiple hν hi hj).trans
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ one_le_slack (by decide : 2 ≠ 0))) (boxDensity_pos hν hi).le)

/-- A centered scalar or a scalar times one spin coordinate. The
remaining channel will only require ordinary bounded comparison. -/
def Mode (ν : ProbabilityMeasure (SpinConfiguration 2)) (l j : ℕ) (F : Observable) : Prop :=
  (j = 0 → IsScalarProbe F ∧ (∫ σ, F σ ∂ν.toMeasure) = 0) ∧
  (j = 1 → ∃ (Y : Observable) (x : Site) (i : Fin 2), IsScalarProbe Y ∧
    DependsOn Y (box (l/2) : Set Site) ∧ x ∈ box (l/2) ∧
    F = (fun σ => Y σ * (σ x).val i))

/-- The two outward prediction estimates (2) and (3) of the actual
thermal-unit argument. They concern one arbitrary finite probe. -/
structure Flow (ν : ProbabilityMeasure (SpinConfiguration 2)) (k : ℕ) (C : ℝ) : Prop where
  scalar : ∀ l m, k ≤ l → l ≤ m → ∀ F : Observable, IsScalarProbe F →
    DependsOn F (box (l/2) : Set Site) → (∫ σ, F σ ∂ν.toMeasure) = 0 →
    prediction F m ≤ C * (Unit.p ν m / Unit.p ν l) * prediction F l
  vector : ∀ l m, k ≤ l → l ≤ m → ∀ Y : Observable, IsScalarProbe Y →
    DependsOn Y (box (l/2) : Set Site) → ∀ x ∈ box (l/2), ∀ i : Fin 2,
    prediction (fun σ => Y σ * (σ x).val i) m ≤
      C * (magnet ν m / magnet ν l) * prediction (fun σ => Y σ * (σ x).val i) l

theorem ordinary (hC : 0 < C) (hl : 0 < l) (hm : l ≤ m)
    (hc : Cost betaChi (box (4*l)) (box l) (cubeWall (4*l)) C)
    (hb : IsBoundedObservable F) (hs : DependsOn F (box (l/2) : Set Site)) :
    prediction F m ≤ C * prediction F l := by
  refine (prediction_le_update (hl.trans_le hm) hm hb).trans ?_
  rw [prediction_wall hb.1]
  have hd := hs.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset
    (show l/2 ≤ l from Nat.div_le_self ..)))
  exact cube_comparison hc hC hl hm (hb.gibbsAverage _)
    ((wall_dependsOn hl hb.1 hd).mono (Finset.coe_subset.mpr Finset.sdiff_subset))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport
end
