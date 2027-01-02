module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Polarize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Family

/-! At reciprocal radius r the second enclosure has radius p/r. Its principal vector pulled back by the dilation is the unique exterior row of the first chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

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

open Fast (vector)
open Twist.Accuracy (Frame)
variable {f : H → ℝ} {Y : Motion H} {p : ℝ}
open Filter
open Twist.Assembly (Principal)
open Twist.Price (Actual)
open UniqueCFT.Geometry.Wedge (conjugate_inv)
variable {κ t l o : ℝ} {R₀ : ℕ → H → ℝ} {X : ℝ → H} {Y₀ : ℕ → H}
local notation "M₁" => planeNet G.net
local notation "S₁" => scaling b (log (p/r))

theorem second_scale (h : Frame e j U b w hD V) (hp : 0 < p) (hr : 0 < r) :
    Acts (generators j c) G.vacuum U S₁ := by
  rw [← forward_cancel (U := V) b hp hr]
  exact (h.acts _ (inv_pos.mpr hp)).inverse.mul (h.acts _ (inv_pos.mpr hr))

include hg hk hK hn u v in
theorem enclosure (h : Frame e j U b w hD V) (hp : 0 < p) (hr : 0 < r)
    (hb : conjugate S₁ D₁ = B)
    (hf : Quest.Value i i' K₁ f z) (hz : z ∈ K₁)
    (he : ∀ a : Test Q c, ∀ α : ℂ, ‖α‖ ≤ 1/2 →
      Cross.Matches i i' K₁ (forward b V p (Mark.trial G.vacuum α (vector j a))) →
      f (forward b V p (Mark.trial G.vacuum α (vector j a))) = F (Mark.trial G.vacuum α (vector j a))) :
    Normal P (Echo.amplitude j G.vacuum F) w (div_pos hD hr) ((S₁).symm z) := by
  have hv := second_scale h hp hr
  refine ⟨Pose.sector hv.inverse hz,fun a ha => ?_⟩
  have hy := Pose.transport hv hb i i' (Pose.unit g hg hk u v ha)
  have hm : S₁ (j (near e w (div_pos hD hr) a).wave) = forward b V p (j a.wave) := by
    rw [← forward_cancel (U := V) b hp hr]
    exact congrArg (forward b V p) (h.large hr a)
  rw [hm] at hy
  rw [← (S₁).inner_map_map,(S₁).apply_symm_apply,P.sample]
  exact polarize hn hK hf h hp a hy (he a)

variable [TopologicalSpace.SeparableSpace H] [(generated (generators j c)).HasOrthogonalProjection]

include hg hk hK hn u v in
theorem principal_vector (h : Frame e j U b w hD V) (hp : 0 < p)
    (hr : r ∈ Ioo (0:ℝ) 1) (hb : conjugate S₁ D₁ = B)
    (hX : Observer.Family P (Echo.amplitude j G.vacuum F) w hD X)
    (hY : Principal M₁ G.vacuum K₁ κ t p l o i i' R₀ Y₀ z) (ht : t ∈ Ioo (1:ℝ) 2)
    (he : ∀ a : Test Q c, ∀ α : ℂ, ‖α‖ ≤ 1/2 →
      Congruence.Scene G (forward b V p (Mark.trial G.vacuum α (vector j a))) 1 κ ∧
      Window.innerForm M₁ G.vacuum κ (Dyadic.step t) 0 p l o
        (forward b V p (Mark.trial G.vacuum α (vector j a))) = F (Mark.trial G.vacuum α (vector j a))) :
    (S₁).symm z = X r := by
  obtain ⟨f,hf,hf'⟩ := readings hY hp ht
  exact (enclosure P g hg hk hn hK u v h hp hr.1 hb hf hY.sector
    (fun a α hα hm => (hf' _ (he a α hα).1 hm).trans (he a α hα).2)).unique g (hX r hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
