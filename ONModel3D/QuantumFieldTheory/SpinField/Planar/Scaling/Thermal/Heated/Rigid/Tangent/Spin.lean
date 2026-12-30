module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Kernel
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free

/-! Arbitrary real components are recovered by summing the
balanced Fourier words. The normalization is that of the radial
kernel of the critical law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Insertion (Base)
open Equator.Rigid (factor)
open Dipole (corr)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {u n : ℕ → ℕ} {hu : ∀ i, 0 < u i} {s : ℕ → ℝ} {k M : ℕ}

open Stress (position)
open Dose.Sphere (unit)
open Reheat (row)
open Reheat.Reconstruction (Balanced ends expansion unbalanced)
open NonGaussian.Bridge.Arm (readCharge)
open Heat.Sign (charge coefficient)

variable {X : Config 2 k} {x : ℕ → Fin k → Site} {μ : Crossing.Spectrum} {Δ : ℝ}

theorem charged_limit (b : Base ν S hS p) (hm : b.Mesh Q u hu)
    (hs : Tendsto s atTop (𝓝[≥] 0)) (hi : Function.Injective X) (hb : ∀ j, ‖X j‖ < 1)
    (hx : Tendsto (fun i => position (reciprocal (u i) (hu i)) ∘ x i) atTop (𝓝 X))
    (q : Fin k → Bool) :
    Tendsto (fun i => (probeUnit ν S p (reciprocal (u i) (hu i))).val^k *
      (readCharge (row (Unit.T ν) (s i) (u i)) (charge q (x i)) -
        readCharge ν (charge q (x i)))) atTop (𝓝 0) := by
  by_cases hq : Balanced q
  · obtain ⟨m,e,he⟩ := hq.arrange
    have hy : Tendsto (fun i => position (reciprocal (u i) (hu i)) ∘ x i ∘ e) atTop
        (𝓝 (X ∘ e)) :=
      tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp hx (e j)
    have ht := balanced_limit b hm hs (hi.comp e.injective) (fun j => hb (e j)) hy
    have hkm : m+m = k := by simpa only [Fintype.card_fin] using Fintype.card_congr e
    refine ht.congr fun i => ?_
    rw [← he,Insertion.charge_reindex,factor,← pow_mul,two_mul,hkm]
  have hν := Length.Return.Active.of_mem (β := betaChi)
    ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩
  rw [← free_unique b.free NonGaussian.Threshold.free_at_chi] at hν
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ambient_row b hm hs] with i h
  have hr := Length.Return.Active.of_mem (Length.in_band h.band)
  rw [← h.state] at hr
  rw [unbalanced hr hq,unbalanced hν hq,sub_zero,mul_zero]

theorem interior_spin (b : Base ν S hS p) (hm : b.Mesh Q u hu) (r : Bond.Radial Q Δ μ)
    (hs : Tendsto s atTop (𝓝[≥] 0)) (hi : Function.Injective X) (hb : ∀ j, ‖X j‖ < 1)
    (hx : Tendsto (fun i => position (reciprocal (u i) (hu i)) ∘ x i) atTop (𝓝 X))
    (l : Fin k → Fin 2) :
    Tendsto (fun i => (unit r ν S p (reciprocal (u i) (hu i))).val^k *
      spinMoment (row (Unit.T ν) (s i) (u i)) l (x i)) atTop (𝓝 (r.K k l X)) := by
  have ht := Dose.Sphere.point r b.free hS b.nonzero (vanishing_reciprocal hm.1 hu) hm.2.1 l hi hx
  have hf := tendsto_finsetSum Finset.univ fun (q : Fin k → Bool) _ =>
    (charged_limit b hm hs hi hb hx q).const_mul (coefficient q l)
  simp only [mul_zero,Finset.sum_const_zero] at hf
  have hz := (hf.const_mul (r.unit.val^k / 2^k)).add ht
  rw [mul_zero,zero_add] at hz
  have hν := Length.Return.Active.of_mem (β := betaChi)
    ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩
  rw [← free_unique b.free NonGaussian.Threshold.free_at_chi] at hν
  refine hz.congr' ?_
  filter_upwards [ambient_row b hm hs] with i h
  have hr := Length.Return.Active.of_mem (Length.in_band h.band)
  rw [← h.state] at hr
  simp only [unit]
  conv_lhs =>
    arg 1
    arg 2
    enter [2,q]
    rw [mul_left_comm,mul_sub]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← expansion hr,← expansion hν]
  rw [mul_pow]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent
end
