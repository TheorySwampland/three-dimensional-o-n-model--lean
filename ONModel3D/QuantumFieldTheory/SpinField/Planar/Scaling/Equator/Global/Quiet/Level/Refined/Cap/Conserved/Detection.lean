module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Divergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Collision.Annulus
import Mathlib.Tactic.Linarith

/-! A single component of the angular response detects an axial current.
The passive rotation test and the two weak divergences have a common annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved

open QFTInfra.CFT Stress.Insertion.Radial
open StressTensor.Unitarity (Angular)
open scoped RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s d : ℝ}
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

open Filter
open scoped Topology
open Stress.Collision (Coefficient Annular rotation turn_skew)
variable {v : Primary G Δ (s+1)}
local notation "A" => angles hc hb (s+1)

theorem detect (hs : 1 < s) (he : (A).C v = (s*(s+1)) • v) (hz : (A).Z v = 0)
    (h : ⟪((A).X v).val,angularVelocity G Δ 0 1 (panel A s v 0 0).val⟫ = 0) : v = 0 := by
  have h₀ : ⟪((A).X v).val,((A).X (panel A s v 0 0)).val⟫ = 0 := by
    change ⟪((A).X v).val,-angularVelocity G Δ 0 1 (panel A s v 0 0).val⟫ = 0
    rw [inner_neg_right,h,neg_zero]
  change ⟪((A).X v).val,((A).X ((s*(s-1)) • v)).val⟫ = 0 at h₀
  rw [map_smul,Submodule.coe_smul,real_inner_smul_right] at h₀
  have hp := zero_lt_one.trans hs
  have hx : (A).X v = 0 := Subtype.ext (inner_self_eq_zero.mp
    ((mul_eq_zero.mp h₀).resolve_left (mul_pos hp (sub_pos.mpr hs)).ne'))
  have hy : (A).Y v = 0 := by rw [← (A).ZX,hx,hz,map_zero,map_zero,sub_zero]
  rw [Angular.C,hx,hy,hz,map_zero,map_zero,map_zero,neg_zero,sub_zero,sub_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (mul_pos hp (by linarith only [hp])).ne'

theorem vanish {ι : Type*} {p : Filter ι} [p.NeBot] {C D : ι → Coefficient}
    (hs : 1 < s) (he : (A).C v = (s*(s+1)) • v) (hz : (A).Z v = 0)
    (ha : Annular p C D)
    (hr : Tendsto (fun i => rotation (C i) (Stress.Collision.turn 0 1) 0 0) p
      (𝓝 ⟪((A).X v).val,angularVelocity G Δ 0 1 (panel A s v 0 0).val⟫)) :
    v = 0 :=
  detect hc hb hs he hz (tendsto_nhds_unique hr (ha.active (turn_skew 0 1) 0 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved
end
