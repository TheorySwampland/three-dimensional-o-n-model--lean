module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Leg
import Mathlib.Tactic.FieldSimp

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
variable {ψ f : RealTest} {z : ℝ}

private theorem cancellation (a r z u Δ : ℝ) (ha : 0 < a) (hu : 0 < u) :
    r^Δ * z = a^Δ * (r^Δ*z/u * (a^(-Δ)*u)) := by
  rw [Real.rpow_neg ha.le]
  have ha' := Real.rpow_pos_of_pos ha Δ
  field_simp

/-- A single box table with spin projection z, evaluated with the
same physical weights at either of two dimensions d ≤ Δ. -/
theorem projected (hf : Full K Δ) (hΔ : Δ < 1) (hd : d ≤ Δ) (hd₀ : 0 < d)
    (F : interior Q 0 r) (i : Fin 2)
    (hF : action s ho halfTurn (inward s 0 r F) = - inward s 0 r F)
    (hz : ∀ j, ⟪inward s 0 r F,state K Δ j⟫ = if j = i then z else 0)
    (hL : 0 < L) (hr : r.val ≤ 16*(L:ℝ))
    (hn : ∀ y, 0 ≤ ψ y) (hm : 0 < ∫ x, ψ x) (hψ : HasCompactSupport ⇑ψ)
    (h₀ : 0 ∉ tsupport ⇑ψ) (hu : tsupport ⇑ψ ⊆ {x | Critical.Interaction.radius x < 16*(L:ℝ)})
    (hb : tsupport ⇑ψ ⊆ {x | ‖x‖ ≤ 5*(L:ℝ)})
    (hp : ∀ y : Point 2, HasSum (fun j : Site => ψ (y-(L:ℝ) • embed j)) 1)
    (hs : tsupport ⇑f ⊆ {x | ‖x‖ ≤ (L:ℝ)/4}) :
    Tendsto (fun N => side N^(d-Δ) • place s 0 (Unity.mesh N)
      (weighed s F.val L (weights (((∫ x, ψ x) / r.val^d) • f) L) N)) atTop
        (𝓝 ((if d = Δ then z else 0) • leg s i f)) := by
  let R : Spacing := ⟨16*(L:ℝ),show 0 < 16*(L:ℝ) by positivity⟩
  have hx : ∀ x ∈ tsupport ⇑ψ, Critical.Interaction.radius x < R.val := fun _ h => hu h
  let H : interior Q 0 R := ⟨leg s i ψ,leg_interior s i hψ h₀ hx⟩
  let f' := ((∫ x, ψ x) / r.val^d) • f
  have hs' : tsupport ⇑f' ⊆ {x | ‖x‖ ≤ (L:ℝ)/4} :=
    (tsupport_smul_subset_right (fun _ => (∫ x, ψ x) / r.val^d) ⇑f).trans hs
  apply compare_unit s F i hm hd
  refine restored s F.val i hL hn hb hp hs' ?_
  refine exchange s ho hf (hd₀.le.trans hd) hΔ F H hr hF
    (leg_odd s i hψ h₀ hx ho) ?_ hL (fun N j _ => weight_bound f' L N j)
  intro j
  rw [hz,show ⟪inward s 0 R H,state K Δ j⟫ =
      (if j = i then R.val ^ (-Δ) * (∫ x, ψ x) else 0) from
    leg_pair s i hψ h₀ hx j]
  by_cases e : j = i
  · rw [ite_eq_left e,ite_eq_left e]
    exact cancellation _ _ _ _ _ R.property hm
  · simp [e]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
