module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Four.Free
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Boundary

/-! Each row carries its own infinite-volume free law. The same-color
comparison is made for that row before summing over all placements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White

open Critical NonGaussian NonGaussian.Pairing MeasureTheory Filter
open scoped Topology
open Stress.Fixed.Construction.Displacement.Report.White
open Length.Return (Active)
open Collision (State)

namespace Weak

open Stress.Fixed.Construction.Displacement.Report.White.Weak
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

variable {ν : State} {n : ℕ}

theorem spinMoment_bound (hν : Active ν)
    (l : Fin n → Fin 2) (z : Fin n → Site) :
    0 ≤ spinMoment ν l z ∧
    spinMoment ν l z ≤ pairSum (sameColor l (fun i j => twoPoint ν (z j - z i) / 2)) Finset.univ := by
  obtain ⟨β,hb,rfl⟩ := hν
  have h := Mesh.planar_input hb.1 (hb.2.trans Threshold.betaChi_le_critical)
  let ν := XY.freeState β
  let S := Finset.univ.image z
  let c (i : Fin n) (x : Site) : ℝ := if x = z i then 1 else 0
  have hc (i) (x) (_ : x ∈ S) : 0 ≤ c i x := by unfold c; split <;> norm_num
  have he (i : Fin n) (σ : SpinConfiguration 2) (b : Fin (2 : ℕ+)) :
      weightedSpin S (c i) σ b = (σ (z i)).val b := by
    have hi : z i ∈ S := Finset.mem_image_of_mem z (Finset.mem_univ i)
    simp [weightedSpin_apply,c,ite_mul,hi]
  have hp : weightedPair ν S c = fun i j => twoPoint ν (z j - z i) / 2 := by
    funext i j
    simp only [weightedPair,he,ν,h.symmetric.coordinate_pair h.reflected.stationary]
    rw [Threshold.twoPoint_eq]
    norm_num
  have hw := weighted_le_sameColor h.symmetric h.positive (Bridge.freeState_opposite hb.1.le) hc l Finset.univ
  rw [hp] at hw
  refine ⟨h.positive n l z,le_trans (le_of_eq ?_) hw⟩
  exact integral_congr_ae (Eventually.of_forall fun σ =>
    Finset.prod_congr rfl fun i _ => (he i σ (l i)).symm)

variable {I : Type} [Fintype I] (u : I → Site) (c : I → Fin 2) {D t : ℝ}

theorem power_le [Nonempty I] (hν : Active ν)
    (hD : 0 ≤ D) (hK : (∑ i, ∑ j, covariance u c ν i j ^ 2) ≤ D^2) (n : ℕ) :
    (∫ p, replica u c p ^ n ∂ν.toMeasure.prod ν.toMeasure) ≤ n.factorial * D^n := by
  rw [powers]
  refine le_trans (Finset.sum_le_sum fun w _ => ?_) (square_bound _ hD hK n)
  have h := spinMoment_bound hν (fun k => c (w k)) (fun k => u (w k))
  exact pow_le_pow_left₀ h.1 h.2 2

theorem replica_exp [Nonempty I] (hν : Active ν)
    (hD : 0 ≤ D) (hK : (∑ i, ∑ j, covariance u c ν i j ^ 2) ≤ D^2)
    (ht : 0 ≤ t) (hd : t * D ≤ 1/2) :
    (∫ p, Real.exp (t * replica u c p) ∂ν.toMeasure.prod ν.toMeasure) ≤ 2 :=
  exponential (continuous_replica u c) ht hD hd (power_le u c hν hD hK)

end Weak

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White
end
