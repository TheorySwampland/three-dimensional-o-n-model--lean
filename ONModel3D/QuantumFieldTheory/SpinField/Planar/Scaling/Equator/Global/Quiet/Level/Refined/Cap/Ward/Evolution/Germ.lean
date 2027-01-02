module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Derivative

/-! Real time derivatives can be read from a vertical displacement.
A spatial equality of vertical germs propagates to all real times. -/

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

variable {ε a : ℝ} {ψ η : ℝ → H} {h : Supports u v b R r}

theorem extend (hε : 0 < ε) (ha : 0 < a)
    (hp : DifferentiableOn ℂ (read u v b h x ψ) (tube ε))
    (he : DifferentiableOn ℂ (read u v b h x η) (tube a))
    (hs : ∀ᶠ θ in 𝓝 (0:ℝ), ⟪row u v b h x 0,ψ θ⟫_ℂ = ⟪row u v b h x 0,η θ⟫_ℂ)
    (ht : t ∈ Compare.interval) : ⟪row u v b h x t,ψ 0⟫_ℂ = ⟪row u v b h x t,η 0⟫_ℂ := by
  have hz := lt_min hε ha
  have hh : EqOn (read u v b h x ψ) (read u v b h x η) (tube (min ε a)) := by
    refine uniqueness hz (hp.mono (small (min_le_left ..))) (he.mono (small (min_le_right ..))) ?_
    filter_upwards [hs] with θ hθ
    simpa [read] using hθ
  simpa [read] using hh (axis hz (opposite ht))

theorem derivative (hε : 0 < ε) (hp : DifferentiableOn ℂ (read u v b h x ψ) (tube ε))
    (ht : t ∈ Compare.interval) {d : ℂ}
    (hd : HasDerivAt (fun θ => ⟪row u v b h x t,ψ θ⟫_ℂ) d 0) :
    HasDerivAt (fun p => ⟪row u v b h x p,ψ 0⟫_ℂ) (Complex.I*d) t := by
  refine Rapidity.axes (hp.differentiableAt ((opened ε).mem_nhds (axis hε (opposite ht)))) ?_ ?_ hd
  · exact .of_forall fun p => by simp [read]
  exact .of_forall fun θ => by simp [read]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
