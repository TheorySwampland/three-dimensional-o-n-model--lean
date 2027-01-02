module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Parallel

/-! Both directions of a physical motion preserve the monochromatic sector. The modular boost acts by the half-space angle representation and physical time translation is a product of two horizontal translations and two boosts. -/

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


structure Preserves (K : Submodule ℂ H) (U : Motion H) : Prop where
  direct : ∀ x ∈ K, U x ∈ K
  inverse : ∀ x ∈ K, U.symm x ∈ K

theorem Preserves.mul (hu : Preserves K U) (hv : Preserves K V) :
    Preserves K (U*V) :=
  ⟨fun x hx => hu.direct _ (hv.direct x hx),fun x hx => hv.inverse _ (hu.inverse x hx)⟩

theorem Preserves.inv (hu : Preserves K U) : Preserves K U⁻¹ :=
  ⟨hu.inverse,hu.direct⟩

theorem act (h : Acts B Ω U V) : Preserves (generated B) V :=
  ⟨fun _ hx => Pose.sector h hx,fun _ hx => Pose.sector h.inverse hx⟩


variable [CompleteSpace H] {G : Ground H} {T : Translation H} {R : ℝ → Motion H}
    {Q : FieldLaw 2} {c Δ : ℝ} {j : space Q →ₗᵢ[ℂ] H}
    {s : Radial.System Q Δ} {d : Scalar.Law Q c Δ}
    {k : Keeps Q Level.Even.Sign.antipode} (g : Placement G j U d k)
    (f : Space G T R) (b : Speed G T)
local notation "K₀" => generated (generators j c)
local notation "C₀" => Mode.core s c
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "M₀" => boostAt G.vacuum (G.net.cut 0)


include g in
theorem boost (t : ℝ) : Preserves K₀ (M₀ (exp t)) := by
  have h (t : ℝ) (x : H) (hx : x ∈ K₀) : M₀ (exp t) x ∈ K₀ := by
    rw [boostAt_eq G.base,Real.log_exp]
    exact (Scalar.angles g.angular c).preserves t x hx
  refine ⟨h t,fun x hx => ?_⟩
  change (M₀ (exp t))⁻¹ x ∈ K₀
  rw [reciprocal]
  exact h _ x hx

include g f in
theorem time
    (hm : ∀ (w : ℂ) z, translation T (plane w) (j z) = j ((Disk.shiftKeeps d.conformal w).act z))
    (t : ℝ) : Preserves K₀ (clock T t) := by
  have h (w : ℂ) : Preserves K₀ (translation T (plane w)) :=
    act (Scalar.translation k g.sign (f.fixed _) c d.conformal w (hm w))
  let L := M₀ (exp (-log 2))
  have he : clock T t = L⁻¹ * (translation T (plane (Timelike.bridge t)) *
      (L * translation T (plane (Timelike.offset t)))) := by
    apply LinearIsometryEquiv.ext
    intro x
    change clock T t x = L.symm (translation T (plane (Timelike.bridge t))
      (L (translation T (plane (Timelike.offset t)) x)))
    dsimp only [L]
    rw [Timelike.parallel f t]
    exact (L.symm_apply_apply _).symm
  rw [he]
  exact (boost g _).inv.mul ((h _).mul ((boost g _).mul (h _)))

include g in
theorem scale
    (hs : ∀ {r : ℝ} (hr : 0 < r) z,
      scaling b (log r) (j z) = j ((Disk.scale_keeps d.scales hr).act z)) (t : ℝ) :
    Preserves K₀ (scaling b t) := by
  rw [← Real.log_exp t]
  exact act (Scalar.dilation k g.sign (scale_fixed b _) c d.scales
    (Real.exp_pos t) (hs (Real.exp_pos t)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient.Sector
end
