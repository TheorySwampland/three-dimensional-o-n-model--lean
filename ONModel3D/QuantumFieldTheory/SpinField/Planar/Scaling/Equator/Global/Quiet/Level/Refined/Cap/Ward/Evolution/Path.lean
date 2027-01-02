module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Angular

/-! An admissible source curve supplies a scalar holomorphic
continuation on an open rectangle about the full time interval. -/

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
open Planar.Recovery.Plane (space)
open Selection.Letter.Packet.Field
variable {Q : FieldLaw 2} {Δ c : ℝ} {s : Radial.System Q Δ} {d : Scalar.Law Q c Δ}
    {j : space Q →ₗᵢ[ℂ] H} (P : Mode.Embedding s d j)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "K₁" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "C₀" => Mode.core s c
variable (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T)
local notation "U₀" => unitary (standard u v)
open Rigid.Special.Axis.Dilation (Space)
open Thermal.Dose.Transport.Physical (inversion radial heats)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Entropy.Pressure (heat)
open Scalar (Test)
open Cayley (Far)
variable {V : ℝ → Motion H} (f : Space G T V)
    {W : Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    (g : Scalar.Placement G j W d k)
local notation "A₀" => radial (inversion b) (scaling b) (heat f.clock)

variable {p : ℝ → Source Q c} {hR : 1 ≤ R.val}

include g in
theorem rotated (hp : Arc d hR p)
    (hA : Mode.Action d j (ratio R hR) (A₀ (1/R.val))) :
    ∃ ε > 0, DifferentiableOn ℂ
      (fun z : ℂ => U₀ z.re (A₀ (1/R.val) (observe P (p z.im)))) (tube ε) := by
  obtain ⟨e,he⟩ := g.disk
  refine angular (ψ := fun θ => A₀ (1/R.val) (observe P (p θ))) (K := standard u v) e.angular (turn d hR (p 0)) ?_
  filter_upwards [hp] with θ hθ
  obtain ⟨hθ,ht⟩ := hθ
  refine ⟨hθ,?_⟩
  rw [observe,P.sample,hA _ (p θ).property,he,← ht]
  rfl

include g in
theorem path (q : Reading B G.vacuum (inversion b) (scaling b) (heat f.clock))
    (h : Supports u v b R r) (hr : r ∈ Ioc (0:ℝ) 1)
    (hp : Arc d hR p) (hA : Mode.Action d j (ratio R hR) (A₀ (1/R.val))) (x : H) :
    ∃ ε > 0, DifferentiableOn ℂ (read u v b h x (observe P ∘ p)) (tube ε) := by
  obtain ⟨a,ha,hd⟩ := rotated P u v b f g hp hA
  obtain ⟨e,he,h₁⟩ := neighbourhood (uniform P hp)
  refine ⟨_,lt_min ha he,analytic u v b f q h hR hr (fun θ hθ => h₁ θ ?_)
    (hd.mono (small (min_le_left ..))) x⟩
  exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right ..)) hθ.1,hθ.2.trans_le (min_le_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
