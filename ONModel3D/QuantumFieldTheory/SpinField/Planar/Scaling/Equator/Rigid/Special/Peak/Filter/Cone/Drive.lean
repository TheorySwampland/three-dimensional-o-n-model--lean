module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Time
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite-energy label curve solves a strong ordinary differential
equation in each fixed finite band. -/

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

open Ray (bend)

def drive (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) :
    Module.End ℂ H := fall J l p - energy J p

theorem bounded_sublevel (hs : Levels K) (U : Module.End ℂ H) (d : ℝ) :
    ∃ V : H →L[ℂ] H, ∀ x ∈ sublevel K d, V x = U x := by
  have := hs.sublevel_finite d
  let W := (U.domRestrict (sublevel K d)).toContinuousLinearMap
  refine ⟨W.comp (sublevel K d).orthogonalProjectionOnto, fun x hx => ?_⟩
  change U ((sublevel K d).starProjection x) = U x
  rw [Submodule.starProjection_eq_self_iff.mpr hx]

variable (hh : Heats J l p) (hs : Levels (unitRadial J l p))
include hh hs

theorem drive_sublevel (hx : x ∈ sublevel T d) : drive J l p x ∈ sublevel T d := by
  have hm : sublevel T d ≤ (sublevel T d).comap (drive J l p) := by
    refine iSup_le fun e z hz => ?_
    change drive J l p z ∈ sublevel T d
    rw [drive,LinearMap.sub_apply,energy_apply hh hs hz]
    exact (sublevel T d).sub_mem
      (layer_le_sublevel (sub_le_self _ zero_le_one |>.trans e.property) (fall_layer hh hs hz))
      ((sublevel T d).smul_of_tower_mem _ (layer_le_sublevel e.property hz))
  exact hm hx

theorem drive_rate (hx : x ∈ core T) : Rate (bend J l p) x (drive J l p x) := by
  refine Submodule.iSup_induction (layer T)
    (motive := fun z => Rate (bend J l p) z (drive J l p z)) hx (fun _ _ hz => ?_)
      ?_ (fun _ _ hu hv => ?_)
  · rw [drive,LinearMap.sub_apply,fall_apply hh hs hz,energy_apply hh hs hz]
    exact Ray.bend_slope hh hs hz
  · rw [map_zero]
    exact Rate.origin _
  rw [map_add]
  exact hu.sum hv

theorem bend_core (hx : x ∈ core T) (ht : 0 ≤ t) : bend J l p t x ∈ core T := by
  obtain ⟨_,hv⟩ := core_sublevel hx
  exact sublevel_core (Ray.bend_sublevel hh hs hv ht)

theorem bend_continuous (hx : x ∈ core T) :
    ContinuousOn (fun t => bend J l p t x) (Ici 0) := by
  obtain ⟨_,hv⟩ := core_sublevel hx
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl | ht
  · simpa only [insert_Ioi] using (Ray.bend_tangent hh hs hv).continuousWithinAt.insert
  exact (Ray.bend_differentiable_band hh hs hv ht).continuousAt.continuousWithinAt

theorem bend_derivative (hx : x ∈ core T) (ht : 0 < t) :
    HasDerivAt (fun s => bend J l p s x)
      ((1+t)⁻¹ • drive J l p (bend J l p t x)) t := by
  obtain ⟨_,hv⟩ := core_sublevel hx
  have hd := (Ray.bend_differentiable_band hh hs hv ht).hasDerivAt
  refine hd.congr_deriv (tendsto_nhds_unique hd.tendsto_slope_zero_right ?_)
  have hr := (drive_rate hh hs (bend_core hh hs hx ht.le)).rescale
    (show 0 < (1+t)⁻¹ by positivity)
  unfold Rate at hr
  refine hr.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs₀ : 0 < s := hs
  rw [Ray.bend_mul hh (by positivity) ht.le,
    show (1+t)⁻¹*s+t+(1+t)⁻¹*s*t = t+s by field_simp; ring]

attribute [local instance] InnerProductSpace.complexToReal

theorem dissipative (hx : x ∈ core T) : ⟪x,drive J l p x⟫_ℝ ≤ 0 := by
  have h := drive_rate hh hs hx
  unfold Rate at h
  refine le_of_tendsto ((tendsto_const_nhds (x := x)).inner (𝕜 := ℝ) h) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht₀ : 0 < t := ht
  rw [real_inner_smul_right,inner_sub_right,real_inner_self_eq_norm_sq,sq]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (Ray.bend_contract hh ht₀.le x) (norm_nonneg x))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
