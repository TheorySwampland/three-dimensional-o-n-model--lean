module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Quadratic.Edge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Limit

/-! Vacuum normalization fixes the first two reflected squares without a degree assumption. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers

open Collision Filter
open FirstZero.Orbit (Cycle)
open Collision.Descent (entry)
open Collision.Lower (mixAt wall direct)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {c : ℝ} {q : Cycle}

variable {Γ : Ring.Gauge}

theorem zero_at (h : SelectedAt ν S z μ Γ q)
    (hp : 0 < c) : LowersAt q ν z Γ c 0 0 := by
  have h0 := (mix_edges_at h hp).direct false false
  refine h0.congr fun p => ?_
  simp only [mul_zero,zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero]
  rfl

theorem first_at (h : SelectedAt ν S z μ Γ q)
    (hp : 0 < c) : LowersAt q ν z Γ c 1 1 := by
  have he := mix_edges_at h hp
  have ht := (he.first.sub ((mix_unit_at h).const_mul (2*(1:ℝ)))).add
    (tendsto_const_nhds (x := (1:ℝ)^2 * 1))
  norm_num at ht
  refine ht.congr' ?_
  filter_upwards [(mix_thin_at q h.control).pos] with p hp'
  have hv : entry (direct (ν p.2.2) z c p.2 (mixAt Γ p.1 p.2)) 0 0 0 0 = 1 :=
    congrArg Complex.re ((Active.surface (h.free p.2.2) z p.2.2 0 ((wall c).height p.2.2)
      (Cloud.cube_prob (n := p.2.2) (x := 0) (r := p.2.1)).1 hp').direct.vacuum)
  simp only [Nat.sub_self, hv,one_pow,mul_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
