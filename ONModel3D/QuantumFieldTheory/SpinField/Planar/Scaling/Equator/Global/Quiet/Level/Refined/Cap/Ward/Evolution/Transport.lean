module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Constancy

/-! Analytic continuation in modular time propagates every small spatial
disk displacement. It also identifies the real time derivative of a
transported exterior probe with its Euclidean angular derivative. -/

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
open Pose (near)
variable {A : Test Q c → ℂ} {w : ℂ} {D : ℝ} {hD : 0 < D}
    {h : Supports u v b R r} {i : Fin 3} {a : ℝ} {y z : Source Q c}

variable (q : Reading (planeNet G.net (ball 0 1)) G.vacuum (inversion b) (scaling b) (heat f.clock))
    (hR : 1 ≤ R.val) (hr : r ∈ Ioc (0:ℝ) 1)
    (hA : Mode.Action d j (ratio R hR) (radial (inversion b) (scaling b) (heat f.clock) (1/R.val)))
local notation "Z₀" => row u v b h x

include q g hR hr hA

theorem track (h : Supports u v b R r) (x : H) (z : Source Q c) :
    ∃ ε > 0, DifferentiableOn ℂ (read u v b h x (observe P ∘ Frame.path d R z)) (tube ε) :=
  by
    refine path (p := Frame.path d R z) (hR := hR) P u v b f g q h hr ?_ ?_ x
    · exact Frame.arc d hR z
    exact hA

theorem spatial (hx : Observer.Normal P A w (mul_pos hD R.property) (Z₀ 0))
    (hs : Frame.Fixed d A w D) (hi : i ≠ 0) (ha : Frame.Short a)
    (hm : Frame.Maps Δ y.val z.val (Frame.normalized i 1 R.val a))
    (ht : t ∈ Compare.interval) :
    ⟪Z₀ t,observe P z⟫_ℂ = ⟪Z₀ t,observe P y⟫_ℂ := by
  obtain ⟨ε,hε,hf⟩ := track P u v b f g q hR hr hA h x z
  obtain ⟨δ,hδ,hg⟩ := track P u v b f g q hR hr hA h x y
  have he := extend (h := h) (x := x) (ψ := observe P ∘ Frame.path d R z)
    (η := observe P ∘ Frame.path d R y) u v b hε hδ hf hg
    (germs (hD := hD) (R := R) (y := y) (z := z) P hx hs hi ha hm) ht
  simpa only [Function.comp_apply,Frame.path_zero] using he

theorem temporal (ht : t ∈ Compare.interval) {m : ℂ}
    (hd : HasDerivAt (fun θ => ⟪Z₀ t,observe P (Frame.path d R y θ)⟫_ℂ) m 0) :
    HasDerivAt (fun p => ⟪Z₀ p,observe P y⟫_ℂ) (Complex.I*m) t := by
  obtain ⟨ε,hε,hf⟩ := track P u v b f g q hR hr hA h x y
  have he := derivative (h := h) (x := x) (ψ := observe P ∘ Frame.path d R y) u v b hε hf ht hd
  simpa only [Function.comp_apply,Frame.path_zero] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
