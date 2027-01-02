module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Sector.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Sector

/-! The inverse hyperboloid chart and the local boosted normalizations preserve the same magnetic sector, including their inverses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient.Sector

open Critical Set Metric
open Planar.Recovery.Plane (space)
open Scalar (generated generators Placement Acts)
open UniqueCFT.Modular (unitary standard)
open UniqueCFT.Modular.Inclusion (Ground boostAt boostAt_eq)
open UniqueCFT.Modular.Table (translation)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion Translation)
open UniqueCFT.Geometry.Pulse (plane)
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (scaling clock)
open Selection.Letter.Packet.Field
open Stress.Insertion.Radial (turn turn_add turn_zero plane_orthogonal)
open Real (exp log)
open scoped Real InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U V W : Motion H} {K : Submodule ℂ H} {Ω : H} {B : Set H}

variable [CompleteSpace H] {G : Ground H} {T : Translation H} {R : ℝ → Motion H}
    {Q : FieldLaw 2} {c Δ : ℝ} {j : space Q →ₗᵢ[ℂ] H}
    {s : Radial.System Q Δ} {d : Scalar.Law Q c Δ}
    {k : Keeps Q Level.Even.Sign.antipode} (g : Placement G j U d k)
    (f : Space G T R) (b : Speed G T)
local notation "K₀" => generated (generators j c)
local notation "C₀" => Mode.core s c
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "M₀" => boostAt G.vacuum (G.net.cut 0)


variable (P : Mode.Embedding s d j)

include g in
theorem rotations (h : Ward.Spin.Rotations C₀)
    (hm : ∀ θ : ℝ, ∀ x ∈ C₀, R θ (P.map x) = P.map (Stress.Insertion.Radial.turn G₀ Δ 1 2 θ x)) (θ : ℝ) :
    Preserves K₀ (R θ) := by
  have h₀ : (1:Fin 3) ≠ 2 := by decide
  have hk (t : ℝ) {x} (hx : x ∈ C₀) : Stress.Insertion.Radial.turn G₀ Δ 1 2 t x ∈ C₀ :=
    h _ (plane_orthogonal h₀ _) _ hx
  have hh (U : Motion H) (t : ℝ)
      (hu : ∀ x ∈ C₀, U (P.map x) = P.map (Stress.Insertion.Radial.turn G₀ Δ 1 2 t x)) :
      ∀ y ∈ K₀, U y ∈ K₀ := by
    let D := (K₀).comap U.toLinearEquiv.toLinearMap
    have hd : IsClosed (D : Set H) :=
      (show IsClosed (K₀ : Set H) from isClosed_closure).preimage U.continuous
    exact fun _ hy => P.total g hd (fun x hx => by
      change U (P.map x) ∈ K₀
      rw [hu x hx]
      exact P.mem (hk t hx)) hy
  refine ⟨hh _ _ (hm θ),hh _ (-θ) ?_⟩
  intro x hx
  rw [LinearIsometryEquiv.symm_apply_eq,hm _ _ (hk _ hx),← turn_add s.geometry.conformal h₀,
    add_neg_cancel,turn_zero s.geometry.conformal h₀]

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical (inversion turn_apply)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Entropy.Pressure (heat)

omit [CompleteSpace H] in
theorem special {J : Conjugation H} (hj : ∀ x ∈ K, J.act x ∈ K)
    (hu : Preserves K U) :
    Preserves K (Thermal.Dose.Transport.Physical.turn J U) := by
  refine ⟨fun x hx => hj _ (hu.direct _ (hj _ hx)),fun x hx => ?_⟩
  change (Thermal.Dose.Transport.Physical.turn J U)⁻¹ x ∈ K
  rw [← map_inv,turn_apply]
  exact hj _ (hu.inverse _ (hj _ hx))

theorem mirror (hk : Pose.UnitPolar G j c)
    (q : Reading (planeNet G.net (ball 0 1)) G.vacuum (inversion b)
      (scaling b) (heat f.clock)) :
    ∀ x ∈ K₀, (inversion b).act x ∈ K₀ := by
  intro x hx
  rw [q.flip]
  exact Mark.invariant (hk q.disk.1 q.disk.2) hx

include g in
theorem normalized (h : Ward.Spin.Rotations C₀)
    (hm : ∀ θ : ℝ, ∀ x ∈ C₀, R θ (P.map x) = P.map (Stress.Insertion.Radial.turn G₀ Δ 1 2 θ x))
    (ht : ∀ (w : ℂ) z, translation T (plane w) (j z) = j ((Disk.shiftKeeps d.conformal w).act z))
    (hs : ∀ {r : ℝ} (hr : 0 < r) z,
      scaling b (log r) (j z) = j ((Disk.scale_keeps d.scales hr).act z))
    (hk : Pose.UnitPolar G j c)
    (q : Reading (planeNet G.net (ball 0 1)) G.vacuum (inversion b)
      (scaling b) (heat f.clock))
    (σ u : ℝ) (k₀ n i : ℕ) : Preserves K₀ (Twist.Sheet.normalize b R σ u k₀ n i) := by
  have h₁ := rotations g P h hm
  have h₂ := time g f ht
  have h₃ := scale g b hs
  have h₄ := mirror f b hk q
  exact (h₃ _).inv.mul ((((h₁ _).mul (boost g _)).mul (h₁ _)).mul
    (((h₂ _).mul (h₃ _)).mul (special h₄ (h₂ _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient.Sector
end
