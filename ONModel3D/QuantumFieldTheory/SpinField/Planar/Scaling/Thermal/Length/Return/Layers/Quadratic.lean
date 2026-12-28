module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Quadratic.Edge
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Quadratic

/-! The two-shell estimate holds for the same mesh in both legs. Its
off-diagonal limit and the uniform diagonal bound pass to averages
over a common finite set of returning radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers

open Collision Filter
open FirstZero.Orbit (Cycle)
open Lower (shortAt mixAt image contact cross edge single contact_sum contact_swap
  cross_sum single_sum edge_sum)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {q : Cycle} {Γ : Ring.Gauge} {c : ℝ}

theorem contact_limit_at (h : SelectedAt ν S z μ Γ q) :
    Tendsto (fun p => contact (ν p.2.2.2) z p.2.2 (shortAt Γ p.1 p.2.2) (shortAt Γ p.2.1 p.2.2))
      q.double (𝓝 (slopeAt q ν z Γ)) := by
  rw [← one_mul (slopeAt q ν z Γ)]
  refine compare_at h zero_lt_one
    (F := fun a => contact (ν a.2) z a) (G := fun a => edge (ν a.2) z a)
    (f := fun x y => Leg.legAt q.main ν z Γ x y / Γ.kernel 0 x) (g := fun _ => 1)
    (fun a => contact_sum (ν a.2) z a) (fun a => edge_sum (ν a.2) z a) ?_ ?_ ?_ (short_unit_at h)
  · intro x y i j hi hj hx _ hy hxy
    exact contact_atom_at h.toSampleAt hi hj hx hy (fun e => hxy.ne' (congrFun e 0))
  · intro x i hi hx _
    exact edge_atom_at h.toSampleAt hi (fun e => hx.ne' (congrFun e 0))
  · intro K hK x hx _
    exact moving_contact_at h.toSampleAt hK (fun e => hx.ne' (congrFun e 0))

theorem cross_limit_at (h : SelectedAt ν S z μ Γ q) (hp : 0 < c) :
    Tendsto (fun p => cross (ν p.2.2.2) z c p.2.2 (shortAt Γ p.1 p.2.2) (shortAt Γ p.2.1 p.2.2))
      q.double (𝓝 (Γ.kernel 0 (image c) * slopeAt q ν z Γ * slopeAt q ν z Γ)) := by
  refine compare_at h hp (F := fun a => cross (ν a.2) z c a) (G := fun a => single (ν a.2) z c a)
    (f := kernelAt q.main ν z Γ c) (g := Leg.legAt q.main ν z Γ (image c))
    (fun a => cross_sum (ν a.2) z c a) (fun a => single_sum (ν a.2) z c a)
    ?_ ?_ ?_ (single_limit_at h hp)
  · intro x y i j hi hj hx hxc hy hyx
    exact cross_atom_at h.toSampleAt hi hj hx hxc hy (hyx.trans hxc)
  · intro x i hi hx hxc
    exact single_atom_at h.toSampleAt hi hx (by linarith only [hp,hxc])
  · exact fun hK _ hx hxc => moving_cross_at h.toSampleAt hK hx hxc

theorem contact_mix_at (h : SelectedAt ν S z μ Γ q) :
    Tendsto (fun p => contact (ν p.2.2) z p.2 (mixAt Γ p.1 p.2) (mixAt Γ p.1 p.2))
      q.spread (𝓝 (slopeAt q ν z Γ)) :=
  mix_limit_at (F := fun a => contact (ν a.2) z a)
    (fun a => contact_sum (ν a.2) z a) (fun a _ _ => contact_swap (ν a.2) z a _ _)
    (contact_bound_at h) (contact_limit_at h)

theorem cross_mix_at (h : SelectedAt ν S z μ Γ q) (hp : 0 < c) :
    Tendsto (fun p => cross (ν p.2.2) z c p.2 (mixAt Γ p.1 p.2) (mixAt Γ p.1 p.2))
      q.spread (𝓝 (Γ.kernel 0 (image c) * slopeAt q ν z Γ * slopeAt q ν z Γ)) :=
  mix_limit_at (F := fun a => cross (ν a.2) z c a)
    (fun a => cross_sum (ν a.2) z c a) (fun a _ _ => Active.cross_comm_at (h.free a.2) z c a _ _)
    (cross_bound_at h hp) (cross_limit_at h hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
