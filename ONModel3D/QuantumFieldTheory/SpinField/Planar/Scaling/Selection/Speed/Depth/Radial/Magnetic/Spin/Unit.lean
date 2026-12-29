module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity.Strong

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical Filter MeasureTheory Stress QFTInfra.Foundation
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Annulus.Symmetry.Physical.Translation (shift)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (flow)
open Thermal.Bond.Single (reciprocalScale)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Letter.Packet.Field.Radial.System Q Δ)
    {r R t : Spacing}
local notation "G" => magneticExtension (normalizedKernel Q)
open Letter.Packet.Field.Radial
open Stress.Fusion.Odd.Layer (normalized)
open Uniqueness.Rank.Radial.Wall.Read (space)
local notation "move" => Annulus.Symmetry.Physical.Translation.shift s

open Letter.Packet.Field.Annulus.Symmetry
open Equator.Rigid (normalizedLaw)
open Stress.Insertion.Radial (flow_symm UnitRadius)
open Stress.Fusion.Odd (Full)
open Stress.Fusion.Odd.Magnet (state)
variable (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    {B d : ℝ} {L : ℕ}
local notation "K" => normalizedKernel Q

open Stress.Fixed.Construction.Mesh.Root (embed)
variable {ψ f : RealTest} {c : ℝ}

theorem weight_bound (f : RealTest) (L N : ℕ) (j : Site) :
    |weights f L N j| ≤ SchwartzMap.seminorm ℝ 0 0 f :=
  (Real.norm_eq_abs _).ge.trans (f.norm_le_seminorm ℝ _)

private theorem dilated (u : ℕ → Ambient Q) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun N => place s 0 (Unity.mesh N) (u N)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  exact (tendsto_zero_iff_norm_tendsto_zero.mp hu).congr fun N =>
    ((place s 0 (Unity.mesh N)).norm_map (u N)).symm

theorem restored (F : Ambient Q) (i : Fin 2) (hL : 0 < L) (hn : ∀ x, 0 ≤ ψ x)
    (hψ : tsupport ⇑ψ ⊆ {x | ‖x‖ ≤ 5*(L:ℝ)})
    (hp : ∀ y : Point 2, HasSum (fun j : Site => ψ (y-(L:ℝ) • embed j)) 1)
    (hf : tsupport ⇑f ⊆ {x | ‖x‖ ≤ (L:ℝ)/4})
    (h : Tendsto (fun N => weighed s F L (weights f L) N -
      c • weighed s (leg s i ψ) L (weights f L) N) atTop (𝓝 0)) :
    Tendsto (fun N => place s 0 (Unity.mesh N) (weighed s F L (weights f L) N)) atTop
      (𝓝 (c • leg s i f)) := by
  have he := (dilated s _ h).add ((Unity.strong s hL hn hψ hp hf i).const_smul c)
  rw [zero_add] at he
  refine he.congr fun N => ?_
  rw [map_sub,map_smul,place_weighed,sub_add_cancel]

/-- A compared signal of higher dimension vanishes in the common
unit. In the equal-dimension case the unknown projection coefficient
is the only remaining scalar. -/
theorem compare_unit (F : Ambient Q) (i : Fin 2) (hc : 0 < c)
    {z : ℝ} (hd : d ≤ Δ)
    (h : Tendsto (fun N => place s 0 (Unity.mesh N)
        (weighed s F L (weights ((c / r.val^d) • f) L) N)) atTop
      (𝓝 ((r.val^Δ*z/c) • leg s i ((c / r.val^d) • f)))) :
    Tendsto (fun N => side N^(d-Δ) • place s 0 (Unity.mesh N)
      (weighed s F L (weights ((c / r.val^d) • f) L) N)) atTop
        (𝓝 ((if d = Δ then z else 0) • leg s i f)) := by
  rcases hd.eq_or_lt with he|he
  · subst d
    have ht : (r.val^Δ*z/c) • leg s i ((c / r.val^Δ) • f) = z • leg s i f := by
      change (r.val^Δ*z/c) • legMap s i ((c / r.val^Δ) • f) = _
      rw [map_smul,smul_smul,div_mul_div_comm,mul_assoc,mul_comm z,
        ← mul_assoc,mul_comm (r.val^Δ) c,mul_div_cancel_left₀ _
          (mul_pos hc (Real.rpow_pos_of_pos r.property Δ)).ne']
      rfl
    rw [ht] at h
    simpa only [sub_self,Real.rpow_zero,one_smul,ite_true] using h
  · have ht : Tendsto (fun N => side N ^ (d-Δ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,neg_sub] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr he)).comp side_top
    simpa only [ite_eq_right he.ne,zero_smul] using ht.smul h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
