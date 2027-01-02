module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Transport

/-! Polarize only the perturbations whose two quarter legs belong to the magnetic sector. These are exact probe states in the second chart. -/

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

theorem probe_trial {K : Submodule ℂ H} (hΩ : G.vacuum ∈ K)
    (h : Echo.Probe i i' K x y) (α : ℂ) :
    Cross.Matches i i' K (Mark.trial G.vacuum α x) := by
  obtain ⟨l,hl,hp⟩ := h.diagonal
  have hh := Origin.scaled (Cross.perturb h.leg hp α) ‖G.vacuum + α • x‖⁻¹
  rw [Complex.ofReal_inv] at hh
  exact ⟨_,K.smul_mem _ (K.add_mem (K.add_mem (K.add_mem hΩ
    (K.smul_mem _ h.first)) (K.smul_mem _ h.second)) (K.smul_mem _ hl)),hh⟩

theorem forward_wave (h : Frame e j U b w hD V) (hp : 0 < p) (a : Test Q c) :
    forward b V p (j a.wave) = j (near e w (div_pos hD hp) a).wave := by
  rw [forward,← h.large hp a]
  exact (V * scaling b (log p⁻¹)).symm_apply_apply _

theorem forward_vector (h : Frame e j U b w hD V) (hp : 0 < p) (a : Test Q c) :
    forward b V p (vector j a) = vector j (near e w (div_pos hD hp) a) := by
  rw [vector,vector,Port.near_norm,map_smul,map_smul,map_smul,forward_wave h hp a]

include hK hn in
theorem polarize (hf : Quest.Value i i' K₁ f z) (h : Frame e j U b w hD V)
    (hp : 0 < p) (a : Test Q c) (hy : Echo.Probe i i' K₁ (forward b V p (j a.wave)) y)
    (he : ∀ α : ℂ, ‖α‖ ≤ 1/2 →
      Cross.Matches i i' K₁ (forward b V p (Mark.trial G.vacuum α (vector j a))) →
      f (forward b V p (Mark.trial G.vacuum α (vector j a))) = F (Mark.trial G.vacuum α (vector j a))) :
    Echo.amplitude j G.vacuum F a = ⟪z,y⟫_ℂ := by
  have hv : forward b V p G.vacuum = G.vacuum := (h.acts _ (inv_pos.mpr hp)).inverse.fixed
  rw [forward_wave h hp a] at hy
  have hl := Echo.normalized hy
  rw [← forward_vector h hp a,Port.near_norm] at hl
  have hr := Stabilizer.response (F := f) (J := F) (x := vector j a) hv
    (fun α hα => he α hα (by rw [Stabilizer.trial_move hv]; exact probe_trial hK hl α))
  rw [Echo.amplitude,← hr,mul_assoc,Echo.recover hf hK hl.leg hl.first hl.second hl.diagonal,
    inner_smul_right,← mul_assoc,← Complex.ofReal_mul,
    mul_inv_cancel₀ (zero_lt_one.trans_le (hn a)).ne',Complex.ofReal_one,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
