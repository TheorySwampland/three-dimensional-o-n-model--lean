module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Sector

/-! The real exterior generators suffice to reduce radial heat to the magnetic sector. Every exact radial preimage of a sector vector is again in that sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone

open Filter Set Real
open scoped Topology InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {u v x : H} {a b C d : ℝ} {N : ℕ}
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial)
variable {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {r t : ℝ}
local notation "B₀" => radial J l p

open Critical
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular.Inclusion (Ground)
open Selection.Letter.Packet.Field
open Scalar (generated generators Placement)
attribute [local instance] InnerProductSpace.complexToReal

variable [CompleteSpace H] {G : Ground H} {U : Motion H}
    {Q : FieldLaw 2} {c Δ : ℝ} {j : space Q →ₗᵢ[ℂ] H}
    {k : Keeps Q Level.Even.Sign.antipode} {σ : Radial.System Q Δ}
    {e : Scalar.Law Q c Δ} (P : Mode.Embedding σ e j)
    (g : Placement G j U e k) (h : Plane.Vertex.Joint Q)
local notation "K₀" => generated (generators j c)

include g h P in
theorem invariant (hr : r ∈ Ioc (0:ℝ) 1) (hb : Mode.Action e j hr (B₀ r))
    (hv : v ∈ K₀) : B₀ r v ∈ K₀ := by
  let D := (K₀).comap (B₀ r).toLinearMap
  have hc : IsClosed (K₀ : Set H) := isClosed_closure
  have hd : IsClosed (D : Set H) := hc.preimage (B₀ r).continuous
  refine P.total g hd (fun x hx => ?_) hv
  change B₀ r (P.map x) ∈ K₀
  rw [P.scale h hx hr hb]
  exact P.mem (Mode.stable σ h e hr hx)

omit [CompleteSpace H] in
theorem reduce {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    (ha : Heats J l p) (hr : r ∈ Ioc (0:ℝ) 1)
    (hk : ∀ y ∈ K, B₀ r y ∈ K) (x : H) :
    K.starProjection (B₀ r x) = B₀ r (K.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hk _ (K.starProjection_apply_mem x)) fun y hy => ?_
  rw [← map_sub,← ha.radial_symmetric hr]
  exact Submodule.starProjection_inner_eq_zero _ _ (hk _ hy)

omit [CompleteSpace H] in
theorem preimage {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    (ha : Heats J l p) (hr : r ∈ Ioc (0:ℝ) 1)
    (hk : ∀ y ∈ K, B₀ r y ∈ K)
    (hv : v ∈ K) (hm : v ∈ range (B₀ r)) : inverse J l p r v ∈ K := by
  apply Submodule.starProjection_eq_self_iff.mp
  apply inj ha hr
  rw [← reduce ha hr hk,forward hm,Submodule.starProjection_eq_self_iff.mpr hv]

omit [CompleteSpace H] in
theorem real (ha : Heats J l p) (hr : r ∈ Ioc (0:ℝ) 1)
    (hv : J.act v = v) (hm : v ∈ range (B₀ r)) : J.act (inverse J l p r v) = inverse J l p r v := by
  apply inj ha hr
  rw [← ha.radial_mirror hr,forward hm,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone
end
