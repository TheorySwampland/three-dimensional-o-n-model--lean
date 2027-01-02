module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Adjoint

/-! Analyticity of the transported readings follows by removing the
source-side radial contraction from a bounded adjoint orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution

open Critical Filter Set Metric
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate)
open Rigid.Special.Axis.Dilation (Speed)
open Thermal.Dose.Transport.Physical (scaling)
open Real (log)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {R : Spacing} {r t : ℝ}
    {x y : H}
local notation "B" => planeNet G.net (ball 0 1)
variable (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T)
local notation "U₀" => unitary (standard u v)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open Rigid.Special.Axis.Dilation (Space)
open Thermal.Dose.Transport.Physical (inversion radial heats)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Entropy.Pressure (heat)
variable {V : ℝ → Motion H} (f : Space G T V)
local notation "A₀" => radial (inversion b) (scaling b) (heat f.clock)

variable {ε C : ℝ} {ψ : ℝ → H}

def read (h : Supports u v b R r) (x : H) (ψ : ℝ → H) (z : ℂ) : ℂ :=
  ⟪row u v b h x (-z.re),ψ z.im⟫_ℂ

def probe (h : Supports u v b R r) (ψ : ℝ → H) (z : ℂ) : H :=
  (Carry.push u v u v (vacuum u v b R r (Compare.clip (-z.re)))
    (h _ (Compare.clip_mem _))).adjoint (ψ z.im)

theorem read_probe (h : Supports u v b R r) (x : H) (ψ : ℝ → H) (z : ℂ) :
    read u v b h x ψ z = ⟪x,probe u v b h ψ z⟫_ℂ :=
  (adjoint_inner_right ..).symm

theorem probe_le (h : Supports u v b R r) (ψ : ℝ → H) (z : ℂ) :
    ‖probe u v b h ψ z‖ ≤ ‖ψ z.im‖ := by
  let L := Carry.push u v u v (vacuum u v b R r (Compare.clip (-z.re)))
    (h _ (Compare.clip_mem _))
  have hn : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one fun y => (bound u v b h y (-z.re)).trans_eq (one_mul _).symm
  refine (L.adjoint.le_opNorm _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) hn

theorem analytic (q : Reading B G.vacuum (inversion b) (scaling b) (heat f.clock))
    (h : Supports u v b R r) (hR : 1 ≤ R.val) (hr : r ∈ Ioc (0:ℝ) 1)
    (hb : ∀ θ ∈ Ioo (-ε) ε, ‖ψ θ‖ ≤ C)
    (hd : DifferentiableOn ℂ (fun z : ℂ => U₀ z.re (A₀ (1/R.val) (ψ z.im))) (tube ε)) (x : H) :
    DifferentiableOn ℂ (read u v b h x ψ) (tube ε) := by
  rw [show read u v b h x ψ = _ from funext (read_probe u v b h x ψ)]
  refine weak ((heats b f).radial_symmetric hr) (Cone.inj (heats b f) hr)
    (opened ε) (fun z hz => (probe_le u v b h ψ z).trans (hb _ hz.2)) (hd.congr ?_) x
  intro z hz
  have ht := opposite hz.1
  simp only [Function.comp_apply,probe,Compare.clip_eq ht,preimage u v b f q h hR hr ht,neg_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
