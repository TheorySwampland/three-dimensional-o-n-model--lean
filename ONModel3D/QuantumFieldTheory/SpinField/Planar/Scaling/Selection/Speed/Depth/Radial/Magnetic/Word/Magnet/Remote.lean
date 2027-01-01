module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Tame

/-! A half-radius recentering gives a uniform pointwise bound for any interior spin, independent of its displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos Growth)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical Topology
variable {ν : State} {M C B α b K U : ℝ} {r N s l d k : ℕ} {X Y : Observable}

open Displacement (step step_mem add_mem)
open QFTInfra.LatticeMaximalCorrelation (incr shift)
open Filter
variable {i : Fin 2} {x y : Site}

open Thermal.Heated.Insertion.Moment (push_tower)

theorem bounded (N : ℕ) (hx : Continuous X) (hb : ∀ σ, |X σ| ≤ B) :
    ∀ σ, |predict N X σ| ≤ B := by
  intro σ
  let μ := (StatisticalMechanics.updateLaw betaChi (box (N-1)) σ).toMeasure
  have h₁ := (IsBoundedObservable.of_continuous hx).integrable
    (StatisticalMechanics.updateLaw betaChi (box (N-1)) σ)
  change |∫ τ, X τ ∂μ| ≤ B
  exact (abs_integral_le_integral_abs).trans
    ((integral_mono h₁.abs (integrable_const B) hb).trans_eq (by simp))

theorem remote (a : Growth ν α C) (hc : UniformCenter ν M) (hm : 0 < M)
    (hN : 2 ≤ N) (hx : x ∈ box (N/2)) (i : Fin 2) :
    ∀ σ, |predict N (spinAt x i) σ| ≤ M * (C*3) * leg ν N := by
  let r := N/2
  have hr : 0 < r := by unfold r; omega
  have hs : r+r ≤ N := by unfold r; omega
  have hu : predict N (QFTInfra.LatticeMaximalCorrelation.shift x (Single.center r i)) =
      predict N (spinAt x i) := by
    rw [spinAt_shift]
    exact push_tower (β := betaChi) (coordinate_bounded 0 i) hx hs hr
  rw [← hu]
  have h₂ : Continuous (QFTInfra.LatticeMaximalCorrelation.shift x (Single.center r i)) :=
    ((Single.center_local hr).continuous i).comp (StatisticalMechanics.continuous_shift x)
  refine bounded N h₂ fun σ => ?_
  have hl : (N:ℝ) ≤ 3*(r:ℝ) := by exact_mod_cast (by unfold r; omega : N ≤ 3*r)
  have hp := (div_le_iff₀ (Nat.cast_pos.mpr hr : (0:ℝ) < r)).mpr hl
  rw [mul_assoc]
  exact (hc r hr i (StatisticalMechanics.shift x σ)).trans
    (mul_le_mul_of_nonneg_left ((Single.leg_le a hr (by omega)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp a.constant_pos.le)
        (leg_pos a.free N).le)) hm.le)

theorem square (hX : Continuous X) (hs : DependsOn X (box N : Set Site))
    (hN : 1 ≤ N) (hb : ∀ σ, |predict N X σ| ≤ B) (hB : 0 ≤ B)
    (he : prediction X N ≤ K) (hr : B*K ≤ M^2) :
    Good N (predict N X) M := by
  have hx := predict_continuous N hX
  have hi := IsBoundedObservable.of_continuous hx
  refine ⟨hx,predict_depends hN hX hs,?_⟩
  have h (σ) : predict N X σ ^ 2 ≤ B * |predict N X σ| := by
    rw [← sq_abs,pow_two]
    exact mul_le_mul_of_nonneg_right (hb σ) (abs_nonneg _)
  unfold Cube.avg
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((hi.integrable (freeCube N)).abs).const_mul B) (.of_forall h)).trans ?_
  rw [integral_const_mul]
  rw [prediction_wall hX.measurable] at he
  exact (mul_le_mul_of_nonneg_left he hB).trans hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
