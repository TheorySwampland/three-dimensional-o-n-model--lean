module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Angular

/-! Restrict all five operators to the common invariant core.
There the commutator identities are identities of endomorphisms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable [CompleteSpace H] {d e : ℝ}
local notation "T" => unitRadial J l p

variable {A B : ℝ → H →L[ℂ] H} {K : H →L[ℂ] H}

namespace Direction

variable (h : Direction J l p A B)
include h

theorem edge_field (hx : x ∈ core T) : bracket (edge J p) (field J A B) x = 0 := by
  refine core_ext h.levels fun y hy => ?_
  rw [bracket_apply,inner_sub_right,h.edge_pair hy (h.field_core hx),
    h.field_pair hy (edge_core h.heats h.levels hx),h.edge_sum hy,h.edge_sum hx,
    inner_zero_right]
  simp only [field,LinearMap.sub_apply,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,(h.cross hy hx).2.1]
  abel

theorem angular_field (hx : x ∈ core T) :
    bracket (angular J A B) (field J A B) x = -dilate l x := by
  refine core_ext h.levels fun y hy => ?_
  have hb := energy_edge h.heats h.levels hx
  rw [LinearMap.neg_apply] at hb
  rw [← hb,bracket_apply,bracket_apply,inner_sub_right,inner_sub_right,
    h.angular_pair hy (h.field_core hx),h.field_pair hy (h.angular_core hx),
    h.energy_pair hy (edge_core h.heats h.levels hx),h.edge_pair hy (energy_core h.heats h.levels hx),
    h.energy_sum hy,h.energy_sum hx,h.edge_sum hy,h.edge_sum hx]
  simp only [angular,field,LinearMap.sub_apply,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,(h.cross hy hx).2.2,(h.swap.cross hy hx).2.2]
  abel

def degree : Module.End ℂ (core T) :=
  (energy J p).restrict fun _ hx => energy_core h.heats h.levels hx

def scale : Module.End ℂ (core T) :=
  (dilate l).restrict fun _ hx => dilate_core h.heats h.levels hx

def axis : Module.End ℂ (core T) :=
  (edge J p).restrict fun _ hx => edge_core h.heats h.levels hx

def angle : Module.End ℂ (core T) :=
  (angular J A B).restrict fun _ hx => h.angular_core hx

def side : Module.End ℂ (core T) :=
  (field J A B).restrict fun _ hx => h.field_core hx

theorem relations : Relations h.degree h.scale h.axis h.angle h.side where
  gd := LinearMap.ext fun x => Subtype.ext (dilate_energy h.heats h.levels x.property)
  gb := LinearMap.ext fun x => Subtype.ext (dilate_edge h.heats h.levels x.property)
  db := LinearMap.ext fun x => Subtype.ext (energy_edge h.heats h.levels x.property)
  gm := LinearMap.ext fun x => Subtype.ext (h.dilate_angular x.property)
  gf := LinearMap.ext fun x => Subtype.ext (h.dilate_field x.property)
  md := LinearMap.ext fun x => Subtype.ext (h.angular_energy x.property)
  mf := LinearMap.ext fun x => Subtype.ext (h.angular_field x.property)
  bf := LinearMap.ext fun x => Subtype.ext (h.edge_field x.property)

end Direction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
