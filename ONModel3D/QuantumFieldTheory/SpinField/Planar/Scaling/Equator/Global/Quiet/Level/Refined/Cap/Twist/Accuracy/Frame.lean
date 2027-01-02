module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Coefficient

/-! Normalize by the physical translation and dilation. The same motion moves every concentric algebra, all real magnetic generators, and the observer at each reciprocal radius. -/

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


structure Frame (e : Scalar.Law Q c Δ) (j : space Q →ₗᵢ[ℂ] H)
    (U : Motion H) (b : Speed G T) (w : ℂ) {D : ℝ} (hD : 0 < D) (V : Motion H) : Prop where
  fixed : V G.vacuum = G.vacuum
  scale : ∀ r, 0 < r →
    conjugate V (planeNet G.net (ball 0 r)) = planeNet G.net (ball w (D*r))
  acts : ∀ r, 0 < r → Acts (generators j c) G.vacuum U (V * scaling b (log r))
  takes : ∀ r, ∀ hr : 0 < r, ∀ a : Test Q c,
    (V * scaling b (log r)) (j (near e w (mul_pos hD hr) a).wave) = j a.wave

include g in
theorem physical_frame (b : Speed G T) (f : Space G T L)
    (ht : Timelike.Positioned b e j)
    (hm : ∀ (w : ℂ) z, translation T (plane w) (j z) = j ((Disk.shiftKeeps e.conformal w).act z))
    (hs : ∀ {r : ℝ} (hr : 0 < r) z,
      scaling b (log r) (j z) = j ((Disk.scale_keeps e.scales hr).act z))
    (w : ℂ) (hD : 0 < D) :
    Frame e j U b w hD (translation T (plane w) * scaling b (log D)) := by
  have hv : translation T (plane w) G.vacuum = G.vacuum := f.fixed _
  refine ⟨?_,?_,?_,?_⟩
  · change translation T (plane w) (scaling b (log D) G.vacuum) = _
    rw [Coefficient.scale_fixed,hv]
  · intro r hr
    rw [conjugate_mul,Coefficient.disk_eq G r,disk_dilate b f,Real.exp_log hD,
      ← Coefficient.disk_eq,Disk.shift_circle f.covariant]
  · intro r hr
    exact ((Scalar.translation k g.sign hv c e.conformal w (hm w)).mul
      (Scalar.dilation k g.sign (Coefficient.scale_fixed b D) c e.scales hD (hs hD))).mul
        (Scalar.dilation k g.sign (Coefficient.scale_fixed b r) c e.scales hr (hs hr))
  intro r hr a
  rw [mul_assoc,← (scaling b).add,← Real.log_mul hD.ne' hr.ne']
  exact ht w ⟨D*r,mul_pos hD hr⟩ a

theorem Frame.disk (f : Frame e j U b w hD V) (hs : Space G T L) (hr : 0 < r) :
    conjugate (V * scaling b (log r)) D₁ = planeNet G.net (ball w (D*r)) := by
  rw [conjugate_mul,Coefficient.disk_eq G 1,disk_dilate b hs,mul_one,Real.exp_log hr,
    ← Coefficient.disk_eq,f.scale r hr]

theorem Frame.large (f : Frame e j U b w hD V) (hr : 0 < r) (a : Test Q c) :
    (V * scaling b (log r⁻¹)) (j (near e w (div_pos hD hr) a).wave) = j a.wave := by
  simpa only [div_eq_mul_inv] using f.takes _ (inv_pos.mpr hr) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
