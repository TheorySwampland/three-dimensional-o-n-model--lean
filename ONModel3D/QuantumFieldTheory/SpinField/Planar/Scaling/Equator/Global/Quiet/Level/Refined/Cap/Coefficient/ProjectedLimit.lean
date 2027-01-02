module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Enclosure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Actual

/-! Transport a principal column to the unit disk. The full rows move by conjugation, and only the projected rows enter the limiting assertion. -/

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

omit [CompleteSpace H] in
theorem commute {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    (h : ∀ x ∈ K, V x ∈ K) (h' : ∀ x ∈ K, V.symm x ∈ K) (x : H) :
    K.starProjection (V.symm x) = V.symm (K.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h' _ (K.starProjection_apply_mem x)) fun y hy => ?_
  rw [← map_sub,← V.inner_map_map,V.apply_symm_apply]
  exact Submodule.starProjection_inner_eq_zero _ _ (h _ hy)

variable [(generated (generators j c)).HasOrthogonalProjection]

include u v in
theorem projected_limit (h : Frame e j U b w hD V) (hp : 0 < p) (hr : 0 < r)
    (hb : conjugate S₁ D₁ = B)
    (hY : Principal M₁ G.vacuum K₁ κ t p l o i i' R₀ Y₀ z)
    (hz : (S₁).symm z = x) :
    ∃ Y : ℕ → H,
      (∀ᶠ n in atTop, Actual u v (R₀ n ∘ S₁) (Y n)) ∧
      Tendsto ((K₁).starProjection ∘ Y) atTop (𝓝 x) := by
  have hv := second_scale h hp hr
  have he : conjugate (S₁)⁻¹ B = D₁ := by rw [← hb,conjugate_inv]
  refine ⟨(S₁).symm ∘ Y₀,?_,?_⟩
  · filter_upwards [hY.actual] with n hn
    exact Carry.moved u v he hv.inverse.fixed hn
  rw [← hz]
  exact (((S₁).symm.continuous.tendsto _).comp hY.limit).congr fun n =>
    (commute (V := S₁) (K := K₁) (fun _ hx => Pose.sector hv hx)
      (fun _ hx => Pose.sector hv.inverse hx) (Y₀ n)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
