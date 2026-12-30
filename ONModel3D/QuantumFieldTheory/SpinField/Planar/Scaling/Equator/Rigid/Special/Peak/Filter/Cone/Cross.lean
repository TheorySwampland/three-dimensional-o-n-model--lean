module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Time
import Mathlib.Tactic.Module

/-! Mixed forms of distinct light factors commute. Their sum and
difference therefore have the same diagonal commutator. -/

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

def angular (J : Conjugation H) (A B : ℝ → H →L[ℂ] H) : Module.End ℂ H :=
  energy J A - energy J B

def field (J : Conjugation H) (A B : ℝ → H →L[ℂ] H) : Module.End ℂ H :=
  edge J A - edge J B

section Pair

omit [CompleteSpace H]

theorem Branch.energy_pair (h : Branch A) (hx : x ∈ common J A) (hy : y ∈ common J A) :
    ⟪x,energy J A y⟫_ℂ = ⟪energy J A x,y⟫_ℂ := by
  rw [energy,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.add_apply,inner_smul_left_eq_smul,inner_smul_right_eq_smul,inner_add_left,
    inner_add_right,h.pair hx.1 hy.1,(h.conjugate J).pair hx.2 hy.2]

theorem Branch.edge_pair (h : Branch A) (hx : x ∈ common J A) (hy : y ∈ common J A) :
    ⟪x,edge J A y⟫_ℂ = ⟪edge J A x,y⟫_ℂ := by
  rw [edge,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    LinearMap.sub_apply,inner_smul_left_eq_smul,inner_smul_right_eq_smul,inner_sub_left,
    inner_sub_right,h.pair hx.1 hy.1,(h.conjugate J).pair hx.2 hy.2]

theorem field_sum (x : H) : angular J A B x + field J A B x = generator A x - generator B x := by
  simp only [angular,field,energy,edge,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply]
  module

end Pair

namespace Direction

variable (h : Direction J l p A B)
include h

theorem common_core : core T ≤ common J A := le_trans (core_common h.heats h.levels) h.factor.common_left

theorem energy_sum (hx : x ∈ core T) :
    energy J p x = energy J A x + energy J B x := by
  have hm := core_common h.heats h.levels hx
  simp only [energy,LinearMap.add_apply,LinearMap.smul_apply,h.factor.generator_eq hm.1,
    (h.factor.conjugate J).generator_eq hm.2]
  module

theorem edge_sum (hx : x ∈ core T) : edge J p x = edge J A x + edge J B x := by
  have hm := core_common h.heats h.levels hx
  simp only [edge,LinearMap.sub_apply,LinearMap.smul_apply,h.factor.generator_eq hm.1,
    (h.factor.conjugate J).generator_eq hm.2]
  module

theorem cross (hx : x ∈ core T) (hy : y ∈ core T) :
    ⟪energy J A x,energy J B y⟫_ℂ = ⟪energy J B x,energy J A y⟫_ℂ ∧
    ⟪edge J A x,edge J B y⟫_ℂ = ⟪edge J B x,edge J A y⟫_ℂ ∧
    ⟪energy J A x,edge J B y⟫_ℂ = ⟪edge J B x,energy J A y⟫_ℂ := by
  have hxa := h.common_core hx
  have hxb := h.swap.common_core hx
  have hya := h.common_core hy
  have hyb := h.swap.common_core hy
  have h₁ := h.factor.first.exchange h.factor.second h.factor.commute
    hxa.1 hxb.1 hya.1 hyb.1
  have h₂ := h.factor.first.exchange (h.factor.second.conjugate J) h.forward
    hxa.1 hxb.2 hya.1 hyb.2
  have h₃ := (h.factor.first.conjugate J).exchange h.factor.second
    (fun _ ht _ hs z => (h.backward _ hs _ ht z).symm) hxa.2 hxb.1 hya.2 hyb.1
  have h₄ := (h.factor.conjugate J).first.exchange (h.factor.conjugate J).second
    (h.factor.conjugate J).commute hxa.2 hxb.2 hya.2 hyb.2
  simp only [energy,edge,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    inner_smul_left_eq_smul,inner_smul_right_eq_smul,inner_add_left,inner_sub_left,
    inner_add_right,inner_sub_right,h₁,h₂,h₃,h₄]
  exact ⟨by module,by module,by module⟩

theorem angular_pair (hx : x ∈ core T) (hy : y ∈ core T) :
    ⟪x,angular J A B y⟫_ℂ = ⟪angular J A B x,y⟫_ℂ := by
  simp only [angular,LinearMap.sub_apply,inner_sub_left,inner_sub_right,
    h.factor.first.energy_pair (h.common_core hx) (h.common_core hy),
    h.factor.second.energy_pair (h.swap.common_core hx) (h.swap.common_core hy)]

theorem field_pair (hx : x ∈ core T) (hy : y ∈ core T) :
    ⟪x,field J A B y⟫_ℂ = ⟪field J A B x,y⟫_ℂ := by
  simp only [field,LinearMap.sub_apply,inner_sub_left,inner_sub_right,
    h.factor.first.edge_pair (h.common_core hx) (h.common_core hy),
    h.factor.second.edge_pair (h.swap.common_core hx) (h.swap.common_core hy)]

theorem edge_pair (hx : x ∈ core T) (hy : y ∈ core T) :
    ⟪x,edge J p y⟫_ℂ = ⟪edge J p x,y⟫_ℂ := by
  rw [h.edge_sum hy,h.edge_sum hx,inner_add_right,inner_add_left,
    h.factor.first.edge_pair (h.common_core hx) (h.common_core hy),
    h.factor.second.edge_pair (h.swap.common_core hx) (h.swap.common_core hy)]

theorem energy_pair (hx : x ∈ core T) (hy : y ∈ core T) :
    ⟪x,energy J p y⟫_ℂ = ⟪energy J p x,y⟫_ℂ := by
  rw [h.energy_sum hy,h.energy_sum hx,inner_add_right,inner_add_left,
    h.factor.first.energy_pair (h.common_core hx) (h.common_core hy),
    h.factor.second.energy_pair (h.swap.common_core hx) (h.swap.common_core hy)]

end Direction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
