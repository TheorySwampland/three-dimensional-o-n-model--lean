module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible.Sample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Continue.Analytic

/-! Compare two visible cluster laws before proving that their
exponents, normalizations or possible contact terms agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Reflect (channel normalized analytic_channel sites axisIndex index injective away near cancel Local)
open Sparse (Compare)
open FirstZero.Ball (Away Analytic)
open UniqueCFT.Kelvin (positions positions_twice)
open Stress.Fusion.Charge (signs)
open scoped Topology

variable {ν : State} {P Q : FieldLaw 2} {m : ℕ} {x : Config 2 (m+m)}

def Order (P Q : FieldLaw 2) (x : Config 2 (m+m)) : Prop :=
  channel (normalizedKernel P) (signs m m) (positions x) ≤
    FirstZero.Ball.weight (index P) x * channel (normalizedKernel Q) (signs m m) x

variable (hν : IsFreeBoundaryState betaChi ν) (ha : Samples ν P) (hb : Samples ν Q)
    (hk : Analytic (normalizedKernel P)) (hl : Analytic (normalizedKernel Q))

include hν ha hb

theorem order (h : Compare ν x) (hi : Function.Injective x) (hz : Away x) : Order P Q x := by
  obtain ⟨u, hu, h₁⟩ := ha
  obtain ⟨_, hv, h₂⟩ := hb
  have hw := (show Tendsto (fun j => FirstZero.Ball.weight (axisIndex ν (u j)) x)
      atTop (𝓝 (FirstZero.Ball.weight (index P) x)) from
    tendsto_finsetProd _ fun i _ =>
      tendsto_const_nhds.rpow (h₁.1.const_mul 2) (.inl (radius_pos (hz i)).ne'))
  apply le_of_forall_pos_le_add
  intro ε hε
  refine le_of_tendsto_of_tendsto (h₁.charge _ (injective hi))
    ((hw.mul_const _).add_const ε) ?_
  filter_upwards [hu.eventually (h ε hε)] with i hi'
  refine ge_of_tendsto (((h₂.charge _ hi).const_mul _).add_const ε) ?_
  filter_upwards [hv.eventually hi'] with j hj
  simpa only [normalized hν] using! hj

include hk hl

theorem order_closure (h : x ∈ closure {y | Compare ν y})
    (hi : Function.Injective x) (hz : Away x) : Order P Q x := by
  have h₁ := ((analytic_channel hk (signs m m) (injective hi)).comp
    (FirstZero.Ball.analytic_positions hz)).continuousAt
  have h₂ := ((FirstZero.Ball.analytic_weight (index P) hz).mul
    (analytic_channel hl (signs m m) hi)).continuousAt
  apply le_of_not_gt
  intro he
  have ht := h₂.tendsto.eventually_lt h₁.tendsto he
  obtain ⟨y, hy, hy₁, hy₂, hy₃⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    (ht.and ((near hz).and ((UniqueCFT.isOpen_distinct_config _).eventually_mem hi)))).exists
  exact hy₁.not_ge (order hν ha hb hy hy₃ hy₂)

omit hb hl in
theorem local_inversion (h : Fuse.Patch m (Compare ν)) :
    Local (index P) (channel (normalizedKernel P) (signs m m)) := by
  obtain ⟨z, hi, hz, hs, hw⟩ := h
  have ht := (UniqueCFT.Kelvin.hasFDerivAt_positions hz).continuousAt.tendsto
  rw [hs] at ht
  refine ⟨z, hi, hz, ?_⟩
  filter_upwards [hw, ht.eventually hw, near hz,
    (UniqueCFT.isOpen_distinct_config _).eventually_mem hi] with y hy he hy₁ hy₂
  have hr := order_closure hν ha ha hk hk (x := positions y) he (injective hy₂) (away hy₁)
  rw [Order, positions_twice] at hr
  have hw' : 0 ≤ FirstZero.Ball.weight (index P) y :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (radius_pos (hy₁ i)).le _
  refine le_antisymm (order_closure hν ha ha hk hk hy hy₂ hy₁) ?_
  refine (mul_le_mul_of_nonneg_left hr hw').trans_eq ?_
  rw [← mul_assoc, mul_comm (FirstZero.Ball.weight (index P) y), cancel hy₁, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible
end
