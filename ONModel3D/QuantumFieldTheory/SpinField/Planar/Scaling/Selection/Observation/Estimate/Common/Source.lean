module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Lower

/-! Expose the local insertion and its magnetic leg on disjoint
fourfold cubes before taking the absolute free-wall prediction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian MeasureTheory Stress.Fixed
open Construction (boxWord)
open Construction.Displacement (origin_mem)
open Stress.Fixed.Gap
open Thermal.Dose (arm)
open Thermal.Dose.Transport (magnet magnet_pos)
open Thermal.Exclusion.Wall.Response.Vector
open Thermal.Exclusion.Wall.Prediction (Pin)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ}
    {r R : ℕ} {z : Site} {X : Observable}

theorem outside_price (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hc : Pin C)
    (hR : 5 ≤ R) {n : ℕ} (l : Fin n → Fin 2) (x : Fin n → Site) (j : Fin n)
    (σ : SpinConfiguration 2) :
    |outside l x j R σ| ≤ (32 * C * magnet ν R) ^ (n - 1) := by
  have h₁ : 0 < R / 5 := by omega
  have h₂ : arm betaChi (box (R-1)) 0 ≤ 32 * C * magnet ν R :=
    Stress.Fixed.Shell.Arm.estimate hν (hc _ h₁) hC h₁ (by omega) (by omega)
  have h₃ := Thermal.Dose.arm_nonneg Threshold.betaChi_pos.le (origin_mem (R-1))
  exact (outside_bound l x j R σ).trans (pow_le_pow_left₀ h₃ h₂ _)

theorem leg_local (hr : 1 ≤ r) (hz : z ∈ box (2048*r))
    (hs : DependsOn X (box r : Set Site)) (i : Fin 2) :
    DependsOn (leg X z i) (box (4096*r) : Set Site) :=
  (leg_support hs hz i).mono (Finset.coe_subset.mpr (Cut.box_subset (by omega)))

theorem leg_price (hC : 0 < C) (hc : Pin C) (hr : 1 ≤ r)
    (hz : z ∈ box (2048*r)) (hd : 20*(r:ℝ) < ‖z‖)
    (hb : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site)) (i : Fin 2) :
    prediction (leg X z i) (4096*r) ≤ C^2 * (prediction X r * prediction (spin i) r) := by
  let x : Fin 2 → Site := ![z,0]
  let F : Fin 2 → Observable := ![X,spin i]
  have hx : Compact.ApartAt x (fun _ => r) := by
    intro j k hj
    fin_cases j <;> fin_cases k <;> simp [x] at hj ⊢ <;> linarith
  have he (j : Fin 2) : x j ∈ box (2048*r) := by
    fin_cases j
    · exact hz
    · exact origin_mem _
  have hF (j : Fin 2) : IsBoundedObservable (F j) := by
    fin_cases j
    · exact hb
    · exact coordinate_bounded 0 i
  have hS (j : Fin 2) : DependsOn (F j) (box r : Set Site) := by
    fin_cases j
    · exact hs
    · exact spin_local i r
  have ht := Infinity.product_price hx (fun _ => hr) (by omega : 0 < 4096*r)
    (fun j => Stress.Fixed.Shell.Arm.move_subset (he j) (by omega)) hC (fun _ => hc _ hr) hF hS
  have hw : boxWord x F = leg X z i := by
    funext σ
    simp [boxWord, x, F, Fin.prod_univ_two, spin, leg, QFTInfra.Lattice.MaximalCorrelation.translate]
    exact .inl rfl
  rw [hw, Fin.prod_univ_two] at ht
  exact ht

theorem leg_estimate (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hc : Pin C) :
    ∃ A > (0 : ℝ), ∀ {r : ℕ} {z : Site} {X : Observable}, 1 ≤ r →
      z ∈ box (2048*r) → 20*(r:ℝ) < ‖z‖ → IsBoundedObservable X →
      DependsOn X (box r : Set Site) → ∀ i : Fin 2,
        prediction (leg X z i) (4096*r) ≤ A * prediction X r * magnet ν (4096*r) := by
  obtain ⟨B,hB,hb⟩ := spin_prediction_upper hν hC hc
  refine ⟨C^2 * B * 512^2, by positivity, ?_⟩
  intro r z X hr hz hd hX hs i
  have h₁ := Face.magnet_le hν hr (by omega : r ≤ 64*r) le_rfl
  have h₂ := Face.magnet_le hν (by omega : 1 ≤ 64*r) (by omega : 64*r ≤ 4096*r) (by omega)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  have hp : prediction (spin i) r ≤ B * (512 * (512 * magnet ν (4096*r))) :=
    (hb r hr i).trans (mul_le_mul_of_nonneg_left h₃ hB.le)
  refine (leg_price hC hc hr hz hd hX hs i).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (prediction_nonneg X r))
    (sq_nonneg C)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
