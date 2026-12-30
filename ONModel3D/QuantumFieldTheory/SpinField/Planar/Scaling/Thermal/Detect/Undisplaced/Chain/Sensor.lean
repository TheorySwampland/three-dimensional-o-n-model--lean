module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Rotation.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Rotation.Table

/-! Comparison of a sensor with a rotated one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Chain

section

variable {β : ℝ}

open MeasureTheory Filter
open scoped Topology
namespace Report
open Stress.Fixed.Construction.Mesh.Chain.Report

open Rotation Critical NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (SpinGroup)

variable {ν : Grid.Law} {W : Grid.Window} {k R N : ℝ} {L : ℕ}

variable (β) in
structure Schedule (ν : Grid.Law) (W : Grid.Window) (k R N : ℝ) (L : ℕ) : Prop where
  control : Rotation.Control β ν R N
  radius : Real.exp (2 * N ^ 5) ≤ R
  kmin : 4 ≤ k
  large : floorCost W k ≤ L
  degree : (L : ℝ) ^ 18 ≤ N
  rotation : PlaneBound ν R N (L ^ 18)

namespace Schedule
open Stress.Fixed.Construction.Mesh.Chain.Report.Schedule

variable (h : Schedule β ν W k R N L)

include h

theorem base : 64 * (1 + |27 * W.price k ^ 2|) ≤ (L : ℝ) :=
  (le_max_right _ _).trans h.large

theorem size : 64 ≤ (L : ℝ) := by
  linarith only [h.base, abs_nonneg (27 * W.price k ^ 2)]

theorem budget : max 2 (27 * W.price k ^ 2) ≤ (L : ℝ) := by
  apply max_le
  · linarith only [h.size]
  · linarith only [h.base, le_abs_self (27 * W.price k ^ 2), abs_nonneg (27 * W.price k ^ 2)]

theorem rate : 32 ≤ Signal.rate (27 * W.price k ^ 2) * (L : ℝ) := by
  rw [Signal.rate, le_inv_mul_iff₀ (by positivity)]
  linarith only [h.base]

theorem tail : (L : ℝ) ^ 12 ≤ N ^ 4 := by
  have h₁ : 1 ≤ (L : ℝ) := by linarith only [h.size]
  exact ((pow_le_pow_right₀ h₁ (show 12 ≤ 18 by decide)).trans h.degree).trans
    (le_self_pow₀ (by linarith only [h.control.large]) (by decide : (4 : ℕ) ≠ 0))

theorem window : Sensor.cost W k ≤ Real.exp N := by
  have h₁ : 1 ≤ (L : ℝ) := by linarith only [h.size]
  have h₂ := (le_self_pow₀ h₁ (by decide : (18 : ℕ) ≠ 0)).trans h.degree
  exact (((le_max_left _ _).trans h.large).trans h₂).trans
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))

variable {I : Type} [Fintype I]

theorem compare {S T : I → SpinConfiguration 2 → ℝ} (hm : (Fintype.card I : ℝ) ≤ (L : ℝ))
    (hs : ∀ i, Posterior.Controlled ν (Signal.rate (27 * W.price k ^ 2))
      (max 2 (27 * W.price k ^ 2)) (S i))
    (ht : ∀ i, Posterior.Controlled ν (Signal.rate (27 * W.price k ^ 2))
      (max 2 (27 * W.price k ^ 2)) (T i))
    (he : Moments ν S T (L ^ 18) (Real.exp (-(N ^ 4)))) :
    Comparison ν S T L := by

  exact ⟨h.size, hm, ⟨_, _, Signal.rate_pos _, by linarith only [h.rate],
      le_max_of_le_left (by norm_num), h.budget, hs, ht⟩,
    ⟨_, _, by simp, (Real.exp_pos _).le, Real.exp_le_exp.mpr (neg_le_neg h.tail), he⟩⟩

theorem moved {S : I → Sensor} (hm : (Fintype.card I : ℝ) ≤ (L : ℝ))
    (hs : ∀ i, (S i).Valid R N) (g : StatisticalMechanics.PhaseDiagram.SpinGroup 3) (v : Point 2) :
    Comparison ν (fun i => ((S i).move g v).signal W ν k) (fun i => (S i).signal W ν k) L := by
  have hR := h.control.length_ge h.radius
  have hd : ((L ^ 18 : ℕ) : ℝ) ≤ 2 * N := by
    rw [Nat.cast_pow]
    linarith only [h.degree, h.control.large]
  exact h.compare hm
    (fun i => (Rotation.Sensor.controlled ((S i).move g v)) W h.control.free h.kmin
      ((hs i).length_ge hR) (hs i).height)
    (fun i => (Rotation.Sensor.controlled (S i)) W h.control.free h.kmin ((hs i).length_ge hR) (hs i).height)
    (h.control.sensor_moments h.radius h.rotation hd W h.kmin h.window hs g v)

end Schedule

end Report

end

section

variable {β : ℝ}

open MeasureTheory Filter
open scoped Topology
namespace Report
open Stress.Fixed.Construction.Mesh.Chain.Report

open Rotation Critical NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram (SpinGroup)

namespace Schedule
open Stress.Fixed.Construction.Mesh.Chain.Report.Schedule

variable {ν : Grid.Law} {W : Grid.Window} {k L : ℕ} {R N M : ℝ} {H : Grid.Marks}
    (h : Schedule β ν W k R N L)

include h

open Posterior.Cluster

variable {I : Type} [Fintype I] {T : Grid.Table I}

theorem row (hm : (Fintype.card (I × Fin 2) : ℝ) ≤ (L : ℝ))
    (hs : ∀ i, Posterior.Controlled ν (Signal.rate (27 * W.price k ^ 2))
      (max 2 (27 * W.price k ^ 2)) (T.signal i)) {f : (I × Fin 2 → ℝ) → ℝ}
    (hf : Posterior.Cluster.Square (ν.toMeasure.prod (Grid.noise I))
      (fun p => f (Grid.report T p.1 p.2)) (Real.exp ((L : ℝ) ^ 2)))
    (he : ∀ y, (∑ i, (y i) ^ 2) ≤ (L : ℝ) ^ 4 → |f y| ≤ Real.exp (-((L : ℝ) ^ 6))) :
    MeanAbs (ν.toMeasure.prod (Grid.noise I)) (fun p => f (Grid.report T p.1 p.2))
      (Real.exp (-((L : ℝ) ^ 2))) :=
  mean_abs h.size hm (Signal.rate_pos _) h.rate (le_max_of_le_left (by norm_num)) h.budget hs
    hf (fun p => he (Grid.report T p.1 p.2))

end Schedule

end Report

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain
end
