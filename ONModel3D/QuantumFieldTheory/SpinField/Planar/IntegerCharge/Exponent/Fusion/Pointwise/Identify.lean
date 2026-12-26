module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Color
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Analytic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word

/-! Shrinking signed probes have the lattice reading as their limit.
Expansion into real components identifies that limit on the entire
open set of separated positions, where each component is analytic. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open Basic Critical Critical.Interaction Scaling Scaling.Collision Scaling.FirstZero
open Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isOpen_setOf_injective_config)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {n : ℕ}
  {D : Critical.Interaction.Kernel 2} {M : MomentFamily 2}

theorem identify (h : Magnetic ν S z μ Δ) (hm : RepresentsMoments μ M)
    (hk : RepresentsSeparated M D) (p : Fin n → Sign) {x : Config 2 n}
    (hx : Function.Injective x) : spin ν z (tags p x) = combine D p x := by
  have ht := bump_limit h p hx
  simp only [expansion (hasProducts_limit h.limit)] at ht
  refine tendsto_nhds_unique ht ?_
  unfold combine
  refine tendsto_finsetSum _ fun l _ => ?_
  exact (Ball.word_limit hm hk l hx (F := fun j i => Collision.Split.bump (x i) j)
    Rotation.radius_tendsto (fun j i => Collision.Split.bump_at (x i) j)).ofReal.const_mul _

theorem analytic (h : Magnetic ν S z μ Δ) (p : Fin n → Sign) {x : Config 2 n}
    (hx : Function.Injective x) : AnalyticAt ℝ (fun y => spin ν z (tags p y)) x := by
  obtain ⟨M,W,hr⟩ := h.reconstructs
  obtain ⟨D,hk,ha⟩ := Ball.exists_analytic hr
  have hc : AnalyticAt ℝ (combine D p) x := by
    unfold combine
    refine Finset.analyticAt_fun_sum _ fun l _ => ?_
    exact analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (ha n l x hx))
  apply hc.congr
  filter_upwards [(isOpen_setOf_injective_config 2 n).mem_nhds hx] with y hy
  exact (identify h hr.1 hk p hy).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
