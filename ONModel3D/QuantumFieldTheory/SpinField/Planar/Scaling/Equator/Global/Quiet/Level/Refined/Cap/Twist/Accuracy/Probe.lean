module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Selected
import Mathlib.Tactic.Linarith

/-! At one cutoff the two bounded self-adjoint tests produce the same lifted magnetic vector up to a Gaussian error. Its pairing with the actual row equals the original trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

open Critical Filter Set Metric
open Real (exp)
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion Translation conjugate)
open Thermal.Dose.Transport.Physical (Stage Heats radial unitRadial disc disk)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Rigid.Special.Axis.Dilation (Space Speed)
open Scalar (generated generators Test Placement Acts)
open Selection.Letter.Packet.Field
open Observer (Compatible trajectory)
open Smear (rate index)
open scoped Topology InnerProductSpace ComplexConjugate
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {c Δ r t d B L : ℝ} {N : ℕ}
    {j : space Q →ₗᵢ[ℂ] H} {s : Radial.System Q Δ} {e : Scalar.Law Q c Δ}
    {G : Ground H} {k : Keeps Q Level.Even.Sign.antipode}
    {U : Motion H} {T : Translation H} {V : ℝ → Motion H}
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {Z : Set H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x : H} {F : ℝ → H}
local notation "K₁" => generated (generators j c)
local notation "A₁" => radial J l p
local notation "D₁" => M (disc 1)
variable (P : Mode.Embedding s e j) (g : Placement G j U e k) (h : Plane.Vertex.Joint Q)
    (hs : Space G T V) (b : Speed G T) (hd : ∀ a, M (disc a) = disk G a)
    (S : Stage M D Z G.vacuum J C l p) (q : Reading (M (disc 1)) G.vacuum J l p)
    (hΩ : ‖G.vacuum‖ = 1)
    {X : ℕ → Row.self (M (disc 1))} {Y : ℕ → Row.self (M (disc 1)).commutant}
    (hB : 0 ≤ B) (he : 0 < d) (hN : (16:ℝ)*(1+d) ≤ N)
    (hp : ∀ n : ℕ, Filtered.Collar.Pair (M := M) q (X n) (Y n) x
      (B*Cone.level n^d) (B*Cone.level n^(d-(N:ℝ))))


include P g h hs b hd S hΩ hB he hN hp in
theorem probe (hL : 0 ≤ L) (ht : t ∈ Icc (-L) L) (hr : r ∈ Ioo (0:ℝ) 1)
    (ha : (r*r)⁻¹ ≤ 1+Boost.Collar.gap L)
    (hA : Mode.Action e j (show r ∈ Ioc (0:ℝ) 1 from ⟨hr.1,hr.2.le⟩) (A₁ r))
    (hf : Compatible J l p F) (hF : J.act (F r) = F r) (hx : x ∈ K₁) (hz : J.act x = x) :
    ∃ ξ ∈ K₁, ⟪F r,ξ⟫_ℂ = trajectory J l p (standard q.disk.1 q.disk.2) F x t ∧
      ‖ξ‖ ≤ B*2^d + Cone.fee B d ∧ ∃ X' Y',
      Cone.Probe.Placed q r t (X (index d L)) (Y (index d L)) X' Y' ∧
      ‖Row.opposite q.disk.1 q.disk.2 Y' - ξ‖ ≤
        2*Cone.fee B d * exp (-Smear.rate d*L^2) ∧
      ‖Row.quarter q.disk.1 q.disk.2 X' - ξ‖ ≤
        2*Cone.fee B d * exp (-Smear.rate d*L^2) := by
  have hi : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1,hr.2.le⟩
  have ht' : |t| ≤ L+2 := (abs_le.mpr ht).trans (by linarith only)
  have hn : (2:ℝ)*d+2 ≤ N := by linarith only [hN,he]
  obtain ⟨hw,hh,_⟩ := Cone.Probe.lift hs b hd S q hΩ hL ht' hi ha hB he.le hn hp
  have hm := Cone.Probe.magnetic P g h q hd S.heats hi hA hx hw
  have hξ := Cone.Probe.fixed q S.heats hi hz hw
  refine ⟨_,hm,?_,hh,Cone.Probe.selected hs b hd S q hΩ hL ht' hi ha hB he.le hN hp⟩
  rw [trajectory,Observer.value_eq S.heats hf hr hw,← J.inner_eq,hF,hξ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
