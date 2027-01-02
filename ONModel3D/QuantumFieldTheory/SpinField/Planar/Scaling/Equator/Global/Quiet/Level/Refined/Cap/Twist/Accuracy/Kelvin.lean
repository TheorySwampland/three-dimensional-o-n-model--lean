module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time.Actual

/-! The unit inversion maps the probe normalized at D/r to the Kelvin probe at D r. It also intertwines complementary readings with the same unit-disk magnetic row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

open Critical Set Metric
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_mul conjugate_commutant)
open Scalar (generated generators Test Placement Acts)
open Pose (near)
open Cayley (Far)
open Channel (output)
open Selection.Letter.Packet.Field
open Observer (Normal)
open scoped Topology InnerProductSpace ComplexConjugate
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {c Δ r R D : ℝ} {w : ℂ}
    {j : space Q →ₗᵢ[ℂ] H} {s : Radial.System Q Δ} {e : Scalar.Law Q c Δ}
    {G : Ground H} {k : Keeps Q Level.Even.Sign.antipode} {U V S : Motion H}
    {B : VonNeumannAlgebra H} {x y z Ω : H}
    {W : Test Q c → ℂ} {F : H → ℝ} {hR : 0 < R} {hD : 0 < D}
local notation "D₁" => planeNet G.net (ball 0 1)
local notation "K₁" => generated (generators j c)
variable (P : Mode.Embedding s e j)
    (g : Placement G j U e k) (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
    (hn : ∀ a : Test Q c, 1 ≤ ‖a.wave‖) (hK : G.vacuum ∈ generated (generators j c))
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    {i : Cyclic B G.vacuum} {i' : Cyclic B.commutant G.vacuum} {Z : ℕ → Row.self B}
local notation "J₀" => polar (standard u v)

open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (scaling disk_dilate disk)
open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Modular.Table (translation)
open Real (log)
variable {T : Translation H} {L : ℝ → Motion H} {b : Speed G T} {hr : 0 < r}


theorem kelvin (e : Scalar.Law Q c Δ) (w : ℂ) (hD : 0 < D)
    (hr : 0 < r) (a : Test Q c) :
    Cayley.radial e (near e w (div_pos hD hr) a) =
      near e w (mul_pos hD hr) (a.circle e w hD) := by
  have h₁ : near e w (div_pos hD hr) a =
      (near e w hD a).resize e.scales (inv_pos.mpr hr) := by
    rw [near,near,Cayley.resize_twice e]
    simp only [div_eq_mul_inv]
  rw [h₁,Cayley.radial_resize,← Port.centre_near,near,near,Cayley.resize_twice e]
  simp only [inv_inv]

include hg hk hn hK u v in
theorem Frame.read_direct [(generated (generators j c)).HasOrthogonalProjection]
    (f : Frame e j U b w hD V) (hr : 0 < r)
    (h : Signal.Represents i i' K₁ F z Z)
    (hi : conjugate (V * scaling b (log r⁻¹)) D₁ = B)
    (hW : ∀ a, Echo.amplitude j G.vacuum F a = W a) :
    Normal P W w (div_pos hD hr)
      ((K₁).starProjection ((V * scaling b (log r⁻¹)).symm z)) :=
  direct P g hg hk hn hK u v h (f.acts _ (inv_pos.mpr hr)) hi (f.large hr) hW

include hg hk hn hK u v in
theorem Frame.read_opposite [(generated (generators j c)).HasOrthogonalProjection]
    (f : Frame e j U b w hD V) (hr : 0 < r)
    (h : Signal.Represents i i' K₁ F z Z)
    (hi : conjugate (V * scaling b (log r)) D₁ = B.commutant)
    (hW : ∀ a : Test Q c, Echo.amplitude j G.vacuum F (a.circle e w hD) = W a)
    (hreal : ∀ a, conj (W a) = W a)
    (hm : Seamless (planeNet G.net)) (hc : Corner.Circles G)
    (hT : Stabilizer.Spatial.Time.Real G j e)
    (hS : Disk.Reflections e.scales e.conformal e.plane G j) :
    Normal P W w (div_pos hD hr)
      ((K₁).starProjection ((V * scaling b (log r)).symm z)) := by
  obtain ⟨S,hv,hj,he⟩ := Pose.swap (d := e) hm hc hS 0 one_pos
  rw [div_one] at he
  have hs := Scalar.inversion k g.sign hv e 0 one_pos hj
  refine opposite P g hg hk hn hK u v h (f.acts _ hr) hi hs he ?_ ?_ hW hreal
  · intro a
    rw [hj,Test.circle_wave,hT]
  intro a
  change (V * scaling b (log r)) (S (j (near e w (div_pos hD hr) a).wave)) = _
  rw [hj,Test.circle_wave]
  change (V * scaling b (log r))
    (j (Cayley.radial e (near e w (div_pos hD hr) a)).wave) = _
  rw [kelvin e w hD hr,f.takes r hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
