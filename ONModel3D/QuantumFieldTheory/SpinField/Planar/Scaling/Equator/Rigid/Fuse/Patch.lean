module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Return
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Continue.Analytic

/-! Extend the sign of an inversion discrepancy from a dense set.
There is no need to test the inverse of any given tested point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation Reflect
open FirstZero.Ball (Away Analytic)
open Stress.Fusion.Charge (signs)
open UniqueCFT.Kelvin (positions positions_twice)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {η : ℝ}
    {m : ℕ} {x : Config 2 (m+m)}

/-- Closure of the test set contains a neighborhood of one separated
tuple fixed by inversion. No uniformity in the tuple is required. -/
def Patch (m : ℕ) (T : Config 2 (m+m) → Prop) : Prop :=
  ∃ z : Config 2 (m+m), Function.Injective z ∧ Away z ∧ positions z = z ∧
    closure {y | T y} ∈ 𝓝 z

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hQ

theorem continuous_discrepancy (hi : Function.Injective x) (hz : Away x) :
    ContinuousAt (fun y : Config 2 (m+m) => discrepancy Q y) x := by
  have hk := normalized_analytic hν hS hp hQ
  exact (((analytic_channel hk (signs m m) (injective hi)).comp
    (FirstZero.Ball.analytic_positions hz)).sub
      ((FirstZero.Ball.analytic_weight (index Q) hz).mul
        (analytic_channel hk _ hi))).continuousAt

include hg

theorem nonpos_of_closure (hi : Function.Injective x) (hz : Away x)
    (hc : x ∈ closure {y | Often ν S p Q y}) : discrepancy Q x ≤ 0 := by
  by_contra! hd
  have hu := (continuous_discrepancy hν hS hp hQ hi hz).eventually (lt_mem_nhds hd)
  obtain ⟨y, hy, hy₁, hy₂, hy₃⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually
    (hu.and ((near hz).and ((UniqueCFT.isOpen_distinct_config _).eventually_mem hi)))).exists
  exact (not_lt_of_ge (Often.nonpos hg hν hS hp hy hy₃ hy₂)) hy₁

theorem Patch.inversion (h : Patch m (Often ν S p Q)) :
    Local (index Q) (channel (normalizedKernel Q) (signs m m)) := by
  obtain ⟨z, hi, hz, hs, hw⟩ := h
  have ht := (UniqueCFT.Kelvin.hasFDerivAt_positions hz).continuousAt.tendsto
  rw [hs] at ht
  refine ⟨z, hi, hz, ?_⟩
  filter_upwards [hw, ht.eventually hw, near hz,
    (UniqueCFT.isOpen_distinct_config _).eventually_mem hi] with y hy he hy₁ hy₂
  have hl := nonpos_of_closure hg hν hS hp hQ (injective hy₂) (away hy₁) he
  rw [discrepancy, positions_twice, sub_nonpos] at hl
  have hw' : 0 ≤ FirstZero.Ball.weight (index Q) y :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (radius_pos (hy₁ i)).le _
  refine le_antisymm (sub_nonpos.mp (nonpos_of_closure hg hν hS hp hQ hy₂ hy₁ hy)) ?_
  refine (mul_le_mul_of_nonneg_left hl hw').trans_eq ?_
  rw [← mul_assoc, mul_comm (FirstZero.Ball.weight (index Q) y), cancel hy₁, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Fuse
end
