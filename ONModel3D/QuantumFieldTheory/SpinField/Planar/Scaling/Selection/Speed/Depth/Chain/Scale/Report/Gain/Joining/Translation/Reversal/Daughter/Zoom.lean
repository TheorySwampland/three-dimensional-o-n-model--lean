module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Display.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Magnify
import Mathlib.Tactic.Ring

/-! Place every depth at its actual lattice scale by composing the same outer dilation with the appropriate number of sensor steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Daughter

open MeasureTheory Critical Stress
open Network Network.Flow
open Recovery.Letter.Restart (wide)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Scaling.Selection.Letter.Packet.Sensor (D)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window (View)
open Precision.Visit (magnify inverse magnify_preserving magnify_view)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Cluster (Scheme)
open scoped Classical
variable {κ : Type} {F : Frame κ} {m a : ℕ} {u r H δ : ℝ}
    (g : Scheme F u r H δ m a)
    {μ : FieldLaw 2} {Δ : ℝ} (hμ : ConformalLaw μ Δ)
    (s : Spacing)
local notation "b" => (Subtype.mk r g.geometry.step : Spacing)
local notation "scale₀" => Precision.Circuit.Prune.Display.spacing g

theorem dilate (n : ℕ) (ω : Field 2) :
    D Δ m (magnify Δ (s * scale₀ n) ω) = magnify Δ (s * scale₀ (n+1)) ω := by
  let a := s * scale₀ n
  let c := s * scale₀ (n+1)
  have hw : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  have he : c.val = (width m:ℝ)⁻¹ * a.val := by
    change s.val*(r*((width m:ℝ)⁻¹)^(n+1)) =
      (width m:ℝ)⁻¹ * (s.val*(r*((width m:ℝ)⁻¹)^n))
    rw [pow_succ]
    ring
  have hc : ((width m:ℝ)^3 / (width m:ℝ)^Δ) * (a.val^(Δ-3)) = c.val^(Δ-3) := by
    rw [he,Real.mul_rpow (inv_pos.mpr hw).le a.property.le,Real.inv_rpow hw.le,
      Real.rpow_sub hw,inv_div,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  apply ContinuousLinearMap.ext
  intro f
  change ((width m:ℝ)^3 / (width m:ℝ)^Δ) • ((a.val^(Δ-3)) •
    ω (Dilation.pull (inverse a) (Dilation.pull (wide m) f))) =
    (c.val^(Δ-3)) • ω (Dilation.pull (inverse c) f)
  rw [smul_smul,hc]
  refine congrArg (_ • ·) (congrArg ω (SchwartzMap.ext fun x => ?_))
  change f ((width m:ℝ) • (a.val⁻¹ • x)) = f (c.val⁻¹ • x)
  rw [smul_smul,he,mul_inv,inv_inv]

theorem magnified (n : ℕ) (ω : Field 2) :
    (D Δ m)^[n] (magnify Δ (s * b) ω) = magnify Δ (s * scale₀ n) ω := by
  induction n with
  | zero =>
    have he : scale₀ 0 = b := Subtype.ext (by
      change r*((width m:ℝ)⁻¹)^0 = r
      rw [pow_zero,mul_one])
    rw [Function.iterate_zero_apply,he]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,dilate]

include hμ in
theorem local_view (n : ℕ) (i : Site) :
    View μ Δ (s * scale₀ n) ((s * scale₀ n).val • embed i)
      (fun ω => ((D Δ m)^[n] (magnify Δ (s * b) ω)).comp (Reference.translate i)) := by
  have he : (fun ω => ((D Δ m)^[n] (magnify Δ (s * b) ω)).comp (Reference.translate i)) =
      (fun ω => (magnify Δ (s * scale₀ n) ω).comp (Reference.translate i)) := by
    funext ω
    rw [magnified g (Δ := Δ) s n ω]
  rw [he]
  exact ⟨(Meet.Restart.preserving hμ i).comp (magnify_preserving hμ _),
    magnify_view _ i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Daughter
end
