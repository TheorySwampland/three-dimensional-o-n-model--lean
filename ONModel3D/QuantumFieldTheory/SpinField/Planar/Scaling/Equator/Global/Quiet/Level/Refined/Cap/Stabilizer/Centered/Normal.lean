module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Represent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Transport

/-! Every normalized magnetic observer for this form belongs to the closed quarter image and is even and vacuum-free. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered

open Critical hiding halfTurn
open Critical.Interaction Filter MeasureTheory Real Set
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space future)
open Selection.Letter.Packet.Field
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Scalar (Test)
open Cayley (Far radial transform)
open Channel (turn shape compact record output)
open scoped Topology InnerProductSpace

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ c : ℝ} {a b : Test Q c} {k : Keeps Q Level.Even.Sign.antipode}
    (s : Radial.System Q Δ) (ho : OrthogonalLaw (normalizedLaw Q))
open Annulus.Symmetry (halfTurn action)
open Plane.Vertex (unit)
local notation "A" => action s ho halfTurn
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Scalar (generated generators Placement)
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {U V : Motion H}
    {s} {ho} {d : Scalar.Law Q c Δ} {z x y : H}
    {v w : Uniqueness.Rank.Radial.Wall.Read.space Q Δ}
    (P : Mode.Embedding s d j) (g : Placement G j U d k)

local notation "K₀" => generated (generators j c)
local notation "C₀" => Mode.core s c
local notation "T₀" => Disk.toDisk d.scales d.conformal d.plane one_pos
local notation "Ω₀" => Stress.Shear.Positive.vacuum (normalizedKernel Q) Δ

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.Pulse (planeNet)
open Metric

variable {P} {W : Test Q c → ℂ} {F : H → ℝ} {p₀ : ℂ} {r : ℝ} {hr : 0 < r}
    (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
    (h₀ : ∀ a : Test Q c, 1 ≤ ‖a.wave‖)
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (u' : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)

include g hg hk h₀ in
theorem normal (e : Intertwines P ho U) (hΩ : ‖G.vacuum‖ = 1) (hu : U G.vacuum = G.vacuum)
    (h : Priced (planeNet G.net (ball p₀ r)) G.vacuum U K₀ F)
    (hw : ∀ a, Echo.amplitude j G.vacuum F a = W a)
    (hx : Observer.Normal P W p₀ hr z) :
    U z = z ∧ ⟪z,G.vacuum⟫_ℂ = 0 ∧ z ∈ (LinearMap.range (Row.quarter u u')).topologicalClosure := by
  let : CompleteSpace K₀ := (show IsClosed (K₀ : Set H) from isClosed_closure).completeSpace_coe
  have hK : G.vacuum ∈ K₀ :=
    Scalar.basic ⟨Scalar.empty Q c,by simp only [Scalar.empty_wave,g.unit]⟩
  obtain ⟨V,hV,he,hj⟩ := Pose.move g p₀ hr
  obtain ⟨b,_⟩ := g.disk
  let m := b.moved hV he
  obtain ⟨y,Z,Y,hZ,hY,hy⟩ := h.rows m.cyclic m.dual hΩ hu hK
    (fun _ hz => e.keeps g hz) (fun _ hz => e.twice g hz)
  have hp := projected g e hV hx.inside
    (hx.unique g (Twist.Accuracy.direct P g hg hk h₀ hK u u' hZ hV he hj hw))
    (hx.unique g (Twist.Accuracy.direct P g hg hk h₀ hK u u' hY hV he hj hw)) hy
  refine ⟨hp.1,hp.2,hx.closed u u' g hg hk ?_⟩
  rw [← funext hw]
  exact Echo.represents hK (h.present hΩ) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
