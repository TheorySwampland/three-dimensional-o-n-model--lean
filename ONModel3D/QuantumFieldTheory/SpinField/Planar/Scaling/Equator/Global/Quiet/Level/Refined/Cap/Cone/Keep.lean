module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Sector.Normalize

/-! Use the magnetic placement on the measured grid to identify its heat family and the inverse of the radial evolution on each permissible modular orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Physics

open Critical Critical.Interaction Filter MeasureTheory Set Metric
open Planar.Recovery.Plane (space)
open Scalar (generated generators Placement Test)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Modular.Table (translation)
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Geometry.Wedge (Motion Translation)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Entropy.Pressure (heat)
open UniqueCFT.Entropy.Isolated (ExteriorFinite)
open Rigid.Special.Axis.Dilation (Space Speed Dilates dilation)
open Thermal.Dose.Transport.Physical (scaling inversion disk disc Stage Heated radial unitRadial)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Equator.Loop.Time
open Selection.Letter.Packet.Field
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Q : FieldLaw 2} {c Δ : ℝ} {j : space Q →ₗᵢ[ℂ] H} {e : Scalar.Law Q c Δ}

open UniqueCFT.Modular (Cyclic standard unitary)
open UniqueCFT.Geometry.Wedge (conjugate)
open Thermal.Dose.Transport.Physical (disk_dilate disk_standard)
open Real (log exp)
variable (a : Physics G j e)
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    {d r : ℝ} {z : H} {X : ℝ → H}
local notation "D₁" => planeNet G.net (ball 0 1)
local notation "K₁" => generated (generators j c)
local notation "J₁" => inversion a.speed
local notation "L₁" => scaling a.speed
local notation "B₁" => heat a.spaceAction.clock
local notation "E₁" => standard u v
local notation "E₂" => standard (And.left a.reading.disk) (And.right a.reading.disk)
local notation "A₁" => radial (inversion a.speed) (scaling a.speed) (heat a.spaceAction.clock)
local notation "U₁" => unitRadial (inversion a.speed) (scaling a.speed) (heat a.spaceAction.clock)
variable {k : Keeps Q Level.Even.Sign.antipode} {U : Motion H}
    {s : Radial.System Q Δ} {w : ℂ} {t D : ℝ} {hD : 0 < D}
    {W : Test Q c → ℂ} (P : Mode.Embedding s e j) (g : Placement G j U e k)
    (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c) (h : Plane.Vertex.Joint Q)
local notation "T₁" => Observer.trajectory J₁ L₁ B₁ E₁ X

include g in
theorem sector : G.vacuum ∈ K₁ :=
  Scalar.basic ⟨Scalar.empty Q c,by simp only [Scalar.empty_wave,g.unit]⟩

include hk in
theorem reflects : ∀ x ∈ K₁, (J₁).act x ∈ K₁ :=
  Coefficient.Sector.mirror a.spaceAction a.speed hk a.unit

include g in
theorem frame (w : ℂ) {D : ℝ} (hD : 0 < D) :
    Twist.Accuracy.Frame e j U a.speed w hD (Coefficient.chart a.speed w D) :=
  Twist.Accuracy.physical_frame g a.speed a.spaceAction a.clock a.translated a.scaled w hD

include g hg h in
theorem compatible (hX : Observer.Family P W w hD X) :
    Observer.Compatible J₁ L₁ B₁ X :=
  hX.compatible h g a.stage.heats (a.action g hg)

include g hg h P in
theorem lift (hr : r ∈ Ioc (0:ℝ) 1) (hz : z ∈ K₁)
    (hm : unitary E₁ (-t) z ∈ range (A₁ r)) :
    Cone.inverse J₁ L₁ B₁ r (unitary E₁ (-t) z) ∈ K₁ := by
  rw [a.standard_eq u v] at hm ⊢
  exact Probe.magnetic P g h a.reading a.disk_net a.stage.heats hr (a.action g hg r hr) hz hm

include g hg h in
theorem continuous (hX : Observer.Family P W w hD X)
    (hΩ : ‖G.vacuum‖ = 1) (hd : 0 < d) (he : U₁ z = exp (-d) • z) :
    Continuous (T₁ z) :=
  (a.admissible u v hΩ hd he).curve a.stage.heats (a.compatible P g hg h hX)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone.Physics
end
