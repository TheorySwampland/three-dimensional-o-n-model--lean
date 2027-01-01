module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Quarter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Inside

/-! The disk modular orbit and its exact radial preimages stay in
the magnetic sector. A real initial vector gives a real lifted orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe

open Filter Set
open Real (exp log)
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation expect expect_apply anti)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate conjugate_commutant)
open Thermal.Dose.Transport.Physical (Stage Heats Heated radial unitRadial disc)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open scoped Topology InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A D : VonNeumannAlgebra H} {P : Set H}
    {Ω x y z : H} {J C : Conjugation H} {l : Flow (Motion H)}
    {p : ℝ → H →L[ℂ] H} {r t K B d ε : ℝ} {N : ℕ}

open Critical
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular.Inclusion (Ground)
open Selection.Letter.Packet.Field
open Scalar (generated generators Placement)
open Thermal.Dose.Transport.Physical (disk)
attribute [local instance] InnerProductSpace.complexToReal

variable {G : Ground H} {V : Motion H}
    {Q : FieldLaw 2} {c Δ : ℝ} {j : space Q →ₗᵢ[ℂ] H}
    {k : Keeps Q Level.Even.Sign.antipode} {σ : Radial.System Q Δ}
    {e : Scalar.Law Q c Δ} (F : Mode.Embedding σ e j)
    (g : Placement G j V e k) (hj : Plane.Vertex.Joint Q)
    (q : Reading (M (disc 1)) G.vacuum J l p)

local notation "K₀" => generated (generators j c)
local notation "D₀" => radial J l p

private theorem equal {B : VonNeumannAlgebra H} (he : A = B)
    (u : Cyclic A Ω) (v : Cyclic A.commutant Ω)
    (a : Cyclic B Ω) (b : Cyclic B.commutant Ω) : standard u v = standard a b := by
  subst B
  rfl

include g in
theorem preserves (hd : ∀ a, M (disc a) = disk G a) (hz : z ∈ K₀) (t : ℝ) :
    (unitary (standard q.disk.1 q.disk.2)) t z ∈ K₀ := by
  obtain ⟨w,_⟩ := g.disk
  have he := equal ((hd 1).trans (Timelike.disk_one G).symm) q.disk.1 q.disk.2 w.cyclic w.dual
  have ha := Scalar.angles w.angular c
  rw [w.sector] at ha
  rw [he]
  exact ha.preserves t z hz

include g hj F in
theorem magnetic (hd : ∀ a, M (disc a) = disk G a) (h : Heats J l p)
    (hr : r ∈ Ioc (0:ℝ) 1) (ha : Mode.Action e j hr (D₀ r))
    (hz : z ∈ K₀) (hm : (unitary (standard q.disk.1 q.disk.2)) (-t) z ∈ range (D₀ r)) :
    inverse J l p r ((unitary (standard q.disk.1 q.disk.2)) (-t) z) ∈ K₀ := by
  let _ : CompleteSpace (K₀) := (show IsClosed (K₀ : Set H) from isClosed_closure).completeSpace_coe
  exact Cone.preimage h hr (fun _ hy => Cone.invariant F g hj hr ha hy)
    (preserves g q hd hz (-t)) hm

theorem fixed (h : Heats J l p) (hr : r ∈ Ioc (0:ℝ) 1)
    (hz : J.act z = z) (hm : (unitary (standard q.disk.1 q.disk.2)) (-t) z ∈ range (D₀ r)) :
    J.act (inverse J l p r ((unitary (standard q.disk.1 q.disk.2)) (-t) z)) = inverse J l p r ((unitary (standard q.disk.1 q.disk.2)) (-t) z) :=
  Cone.real h hr (by rw [modular q,hz]) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Probe
end
