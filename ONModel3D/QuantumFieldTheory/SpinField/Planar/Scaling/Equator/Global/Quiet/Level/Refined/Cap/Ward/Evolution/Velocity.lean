module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Variation.Stationary
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The vertical derivative exists by analyticity. The centered angular
difference therefore computes it exactly, and the resulting time
equation is valid on the entire open interval. -/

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
open Stress.Insertion.Radial (Regular flow)
variable (q : Reading (planeNet G.net (ball 0 1)) G.vacuum (inversion b) (scaling b) (heat f.clock))
    (hR : 1 ≤ R.val) (hr : r ∈ Ioc (0:ℝ) 1)
    (hA : Mode.Action d j (ratio R hR) (radial (inversion b) (scaling b) (heat f.clock) (1/R.val)))
    (j₀ : Plane.Vertex.Joint Q) {l : Spacing}
local notation "Z₀" => row u v b h x
local notation "L₀" => value P u v b h x

theorem vertical {ψ : ℝ → H} {ε : ℝ} (he : 0 < ε)
    (hd : DifferentiableOn ℂ (read u v b h x ψ) (tube ε))
    (ht : t ∈ Compare.interval) :
    DifferentiableAt ℝ (fun θ => ⟪Z₀ t,ψ θ⟫_ℂ) 0 := by
  let z := ((-t:ℝ):ℂ)
  have hs := hd.differentiableAt ((opened ε).mem_nhds (axis he (opposite ht)))
  have hv : HasDerivAt (fun p : ℂ => z + p * Complex.I) Complex.I ((0:ℝ):ℂ) := by
    simpa only [one_mul] using (((hasDerivAt_id' ((0:ℝ):ℂ)).mul_const Complex.I).const_add z)
  have hh := (hs.hasDerivAt.comp_of_eq ((0:ℝ):ℂ) hv (by simp [z])).comp_ofReal
  simpa only [Function.comp_def,read,z,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,zero_add,add_zero,neg_zero,neg_neg]
    using hh.differentiableAt

include q g hR hr hA j₀

theorem velocity (hl : Regular l.val) (y : Source Q c) (t : ℝ) (ht : t ∈ Compare.interval) :
    HasDerivAt (fun p => L₀ p (flow K₁ Δ (Variation.radius l) (Channel.output s false y.property)))
      (Complex.I * L₀ t ((-R.val/2) • difference R (Variation.regular hl) 0
        (Channel.output s false y.property))) t := by
  let c := shrink d (Variation.regular hl).radius y
  obtain ⟨ε,he,hf⟩ := path P u v b f g q h hr (Frame.arc d hR c) hA x
  have hd := (Variation.angular P j₀ hl R (Z₀ t) y).unique (vertical u v b he hf ht)
  have hv := temporal P u v b f g q hR hr hA (h := h) (x := x) (y := c) ht hd
  have hg : observe P c =
      P.map (flow K₁ Δ (Variation.radius l) (Channel.output s false y.property)) :=
    congrArg P.map (Mode.farther s j₀ d false y.property (Variation.regular hl).radius)
  rw [hg] at hv
  exact hv

theorem space_equation (hx : Observer.Normal P A w (mul_pos hD R.property) (Z₀ 0))
    (hs : Frame.Fixed d A w D) (hl : Regular l.val) (i : Fin 3) (hi : i ≠ 0)
    (t : ℝ) (ht : t ∈ Compare.interval) (y : Source Q c) :
    L₀ t (difference R (Variation.regular hl) i (Channel.output s false y.property)) = 0 :=
  Variation.stationary P j₀ hl R hi (Z₀ t) y
    (fun _ h₁ _ hm => spatial (hD := hD) P u v b f g q hR hr hA hx hs hi h₁ hm ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
