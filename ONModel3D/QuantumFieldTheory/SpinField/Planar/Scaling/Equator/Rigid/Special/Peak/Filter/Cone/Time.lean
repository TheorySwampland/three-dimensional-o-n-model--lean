module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Bracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! The time commutators hold on the algebraic sum of radial
layers. Dilation is skew there even without a common smooth domain. -/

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

attribute [local instance] InnerProductSpace.complexToReal

open Ray (lower raise lower_mem raise_mem)

omit [CompleteSpace H] in
theorem bracket_apply (U V : Module.End ℂ H) (x : H) :
    bracket U V x = U (V x) - V (U x) := rfl

theorem core_ext (h : Levels K)
    (he : ∀ z ∈ core K, ⟪z,x⟫_ℂ = ⟪z,y⟫_ℂ) : x = y := by
  refine Ray.eq_of_layer_test h fun e z hz => ?_
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,he z (layer_core hz)]

theorem core_ext_layer (h : Levels K)
    (he : ∀ e, ∀ z ∈ layer K e, ⟪z,x⟫_ℂ = ⟪z,y⟫_ℂ) : x = y := by
  refine Ray.eq_of_layer_test h fun e z hz => ?_
  rw [real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,he e z hz]

variable (hh : Heats J l p) (hs : Levels (unitRadial J l p))
include hh hs

theorem energy_core (hx : x ∈ core T) : energy J p x ∈ core T := by
  refine core_map _ (fun d x h => ?_) hx
  rw [energy_apply hh hs h]
  exact (core T).smul_of_tower_mem _ (layer_core h)

theorem edge_core (hx : x ∈ core T) : edge J p x ∈ core T := by
  refine core_map _ (fun d x h => ?_) hx
  rw [edge_apply hh hs h]
  exact (core T).smul_of_tower_mem _
    ((core T).add_mem (layer_core (lower_mem d x)) (layer_core (raise_mem d x)))

theorem dilate_core (hx : x ∈ core T) : dilate l x ∈ core T := by
  refine core_map _ (fun d x h => ?_) hx
  rw [dilate_apply hh hs h]
  exact (core T).smul_of_tower_mem _
    ((core T).sub_mem (layer_core (lower_mem d x)) (layer_core (raise_mem d x)))

theorem dilate_rate (hx : x ∈ core T) :
    Rate (stretch l) x (dilate l x) ∧ Rate (shrink l) x (-(dilate l x)) := by
  refine Submodule.iSup_induction (layer T)
    (motive := fun x => Rate (stretch l) x (dilate l x) ∧ Rate (shrink l) x (-(dilate l x)))
    hx (fun d x h => ?_) ?_ (fun x y hx hy => ?_)
  · rw [dilate_apply hh hs h]
    exact ⟨stretch_rate hh hs h,shrink_rate hh hs h⟩
  · rw [map_zero,neg_zero]
    exact ⟨Rate.origin _,Rate.origin _⟩
  rw [map_add,neg_add]
  exact ⟨hx.1.sum hy.1,hx.2.sum hy.2⟩

theorem dilate_skew (hx : x ∈ core T) (hy : y ∈ core T) :
    ⟪x,dilate l y⟫_ℂ = -⟪dilate l x,y⟫_ℂ := by
  have h₁ := (dilate_rate hh hs hx).2.inner_left y
  rw [inner_neg_left] at h₁
  refine tendsto_nhds_unique ((dilate_rate hh hs hy).1.inner_right x) (h₁.congr fun t => ?_)
  rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, inner_sub_left,
    inner_sub_right, stretch_pair]

theorem dilate_energy (hx : x ∈ core T) :
    bracket (dilate l) (energy J p) x = edge J p x := by
  refine core_eq _ _ (fun d x h => ?_) hx
  rw [bracket_apply, energy_apply hh hs h, LinearMap.map_smul_of_tower,
    dilate_apply hh hs h, LinearMap.map_smul_of_tower (energy J p), map_sub,
    energy_apply hh hs (lower_mem d x),energy_apply hh hs (raise_mem d x),edge_apply hh hs h]
  module

theorem energy_edge (hx : x ∈ core T) :
    bracket (energy J p) (edge J p) x = (-dilate l) x := by
  refine core_eq _ _ (fun d x h => ?_) hx
  rw [bracket_apply, energy_apply hh hs h, LinearMap.map_smul_of_tower,
    edge_apply hh hs h, LinearMap.map_smul_of_tower (energy J p), map_add,
    energy_apply hh hs (lower_mem d x),energy_apply hh hs (raise_mem d x),
    LinearMap.neg_apply,dilate_apply hh hs h]
  module

theorem dilate_edge (hx : x ∈ core T) :
    bracket (dilate l) (edge J p) x = energy J p x := by
  refine core_eq _ _ (fun d x h => ?_) hx
  rw [bracket_apply, energy_apply hh hs h, edge_apply hh hs h, dilate_apply hh hs h,
    LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower (edge J p),map_add,map_sub,
    edge_apply hh hs (lower_mem d x), edge_apply hh hs (raise_mem d x),
    dilate_apply hh hs (lower_mem d x), dilate_apply hh hs (raise_mem d x),
    Ray.diagonal hh hs h]
  module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
