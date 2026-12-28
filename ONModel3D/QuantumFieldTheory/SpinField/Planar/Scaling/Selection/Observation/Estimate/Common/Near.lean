module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Gain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Local magnetic cancellation for an arbitrary word. Select the
coefficient before choosing the number of legs, their labels, their
positions, or the outer radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical NonGaussian MeasureTheory Stress.Fixed
open Construction (Apart)
open Thermal.Dose.Transport (magnet magnet_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C κ : ℝ}

theorem near (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hsingle : Single.Bound ν C κ) :
    ∃ B D : ℝ, 1 ≤ B ∧ 1 ≤ D ∧
    ∀ {r : ℕ} {z : Site} {X : Observable}, 1 ≤ r → z ∈ box (2048*r) →
      20*(r:ℝ) < ‖z‖ → IsScalarProbe X → DependsOn X (box r : Set Site) →
      ∃ b : ℝ, |b| ≤ B * prediction X r ∧
        ∀ {R n : ℕ} (l : Fin n → Fin 2) (x : Fin n → Site) (j : Fin n),
          B * r ≤ R → Apart x R →
          |moment ν l x X (x j + z) - b * spinMoment ν l x| ≤
            B * prediction X r * ((4096*(r:ℝ))/R)^κ * (D * magnet ν R)^n := by
  obtain ⟨W,hW,hw⟩ := Thermal.Exclusion.Wall.Prediction.pin Current.bounded_twist
  obtain ⟨A,hA,ha⟩ := leg_estimate hν hW hw
  let B := 4096 * (1 + C) + C * A
  let D := 1 + 32 * W
  have hB : 4096 ≤ B := by unfold B; nlinarith
  have hD : 1 ≤ D := by unfold D; linarith
  have hu : C * A ≤ B := by unfold B; linarith
  refine ⟨B,D,by linarith,hD,?_⟩
  intro r z X hr hz hd hX hs
  have hl : 1 ≤ 4096*r := by omega
  have hm := magnet_pos hν hl
  have hx := prediction_nonneg X r
  have hv : Single.Vector (leg X z) := Single.Vector.scalar (Gap.Infinity.shift_scalar z hX)
  obtain ⟨b,hb,hf⟩ := hsingle (4096*r) hl (A * prediction X r * magnet ν (4096*r))
    (by positivity) (leg X z) hv (leg_bounded hX.bounded z) (leg_local hr hz hs)
    (ha hr hz hd hX.bounded hs)
  refine ⟨b,hb.trans ?_,?_⟩
  · rw [div_le_iff₀ hm]
    exact (show C * (A * prediction X r * magnet ν (4096*r)) =
      C*A * prediction X r * magnet ν (4096*r) by ring).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hx) hm.le)
  intro R n l x j hR hsep
  have h₀ : 4096*r ≤ R := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg r)).trans hR
  have h₁ : 5 ≤ R := by omega
  have h₂ : C * ↑(4096*r) ≤ (R : ℝ) := by
    push_cast
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (show C * 4096 ≤ B by unfold B; nlinarith)
      (Nat.cast_nonneg r)).trans hR
  let Y : Observable := fun σ => leg X z (l j) σ - b * (σ 0).val (l j)
  have hY : IsBoundedObservable Y :=
    (leg_bounded hX.bounded z _).sub ((coordinate_bounded 0 _).smul b)
  have hS : DependsOn Y (box R : Set Site) := by
    intro σ τ he
    have eq := leg_local hr hz hs (l j) (fun i hi => he i (Cut.box_subset h₀ hi))
    unfold Y
    rw [eq,he _ (Construction.Displacement.origin_mem R)]
  rw [leg_eq l x j hν hX.bounded]
  change |∫ σ, Y σ * rest l x j σ ∂ν.toMeasure| ≤ _
  rw [outside_integral l x j hν (by omega : 0 < R) hsep hY hS]
  have hmr := magnet_pos hν (show 0 < R by omega)
  have hout (σ) : |outside l x j R σ| ≤ (D * magnet ν R)^(n-1) :=
    (outside_price hν hW hw h₁ l x j σ).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (show 32 * W ≤ D by unfold D; linarith) hmr.le) _)
  refine (hf R h₂ (l j) _ (outside_bounded l x j R) (outside_depends l x j (by omega) hsep)
    _ hout).trans ?_
  have hn : 1 ≤ n := by have := j.isLt; omega
  have hpow : (D * magnet ν R)^n = (D * magnet ν R) * (D * magnet ν R)^(n-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hn]
  push_cast
  rw [hpow]
  calc
    _ = C*A * prediction X r * ((4096*(r:ℝ))/R)^κ *
         (magnet ν R * (D*magnet ν R)^(n-1)) := by field_simp
    _ ≤ _ := by
      have hmg := le_mul_of_one_le_left hmr.le hD
      gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
