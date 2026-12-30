module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Law.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Law.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Closed
import Mathlib.Tactic.FieldSimp

/-! Equality of remote derivative readings gives equality in each radial
layer. A reading of one gradient raises the grading by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Law

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion Translation)
open UniqueCFT.Geometry.Pulse (plane)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Thermal.Dose.Transport.Physical renaming radial → evolve
open Equator.Peak.Wall.Width (output output_injective)
open WallFilter.Action (Acts Moves)
open Cone (Rate)
open Filter Set
open scoped InnerProductSpace Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {M : Translation H} {x y z w : H} {a d e t : ℝ}
local notation "T" => unitRadial J l p

variable {L : Ladder (layer (unitRadial J l p))} {i j : Fin 3}

private theorem large (ha : 0 < a) :
    Tendsto (fun r : ℝ => a/r) (𝓝[>] 0) atTop := by
  simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ha

variable (hh : Heats J l p) (hs : Levels (unitRadial J l p)) (h : Acts M J l p L)
    (ha : 0 < a)
include hh hs h ha

theorem commuting (he : ∀ᶠ t in atTop, ∃ y,
    Pairing J l p L t i (evolve J l p (a/t) x) y ∧
    Pairing J l p L t j (evolve J l p (a/t) w) y) (d : ℝ) :
    L.P d i (part T d x) = L.P d j (part T d w) := by
  let z := L.P d i (part T d x) - L.P d j (part T d w)
  have hz : z ∈ layer T (d+1) := (layer T _).sub_mem
    (L.grade (part_mem T d x) i) (L.grade (part_mem T d w) j)
  have hv : ∀ᶠ r : ℝ in 𝓝[>] 0, dualBlock L i (d+1) z (evolve J l p r x) =
      r^(0:ℝ) • dualBlock L j (d+1) z (evolve J l p r w) := by
    filter_upwards [(large ha).eventually he,self_mem_nhdsWithin] with r hr hp
    obtain ⟨y,hx,hw⟩ := hr
    rw [Real.rpow_zero,one_smul]
    have hp' : 0 < r := hp
    simpa only [show a/(a/r) = r by field_simp] using (hx hz).symm.trans (hw hz)
  have hc := coefficient hh hs hv d
  rw [sub_zero,single hh h (part_mem T d x) hz,single hh h (part_mem T d w) hz] at hc
  exact pair_separates hh hc

theorem closed {v : Fin 3 → H} (he : ∀ i j, ∀ᶠ t in atTop, ∃ y,
    Pairing J l p L t i (evolve J l p (a/t) (v j)) y ∧
    Pairing J l p L t j (evolve J l p (a/t) (v i)) y) (d : ℝ) :
    L.Closed d (fun i => part T d (v i)) :=
  fun i j => commuting hh hs h ha (he i j) d

theorem gradient (he : ∀ᶠ t in atTop,
    Pairing J l p L t i (evolve J l p (a/t) x) (output J l p t (evolve J l p (a/t) y)))
    (d : ℝ) :
    part T d y = a⁻¹ • L.P (d-1) i (part T (d-1) x) := by
  let z := part T d y - a⁻¹ • L.P (d-1) i (part T (d-1) x)
  have hz : z ∈ layer T d := by
    refine (layer T _).sub_mem (part_mem T d y) ((layer T _).smul_of_tower_mem _ ?_)
    simpa only [sub_add_cancel] using L.grade (part_mem T (d-1) x) i
  have hv : ∀ᶠ r : ℝ in 𝓝[>] 0, covector J p z (evolve J l p r y) =
      r^(1:ℝ) • (a⁻¹ • dualBlock L i d z) (evolve J l p r x) := by
    filter_upwards [(large ha).eventually he,self_mem_nhdsWithin] with r hr hp
    have hp' : 0 < r := hp
    have hc := hr hz
    rw [show a/(a/r) = r by field_simp,pair_output] at hc
    rw [Real.rpow_one,smul_apply,← hc,smul_smul,smul_smul,
      show r*a⁻¹*(a/r) = 1 by field_simp,one_smul]
  have hc := coefficient hh hs hv d
  rw [smul_apply,single hh h (part_mem T (d-1) x) hz,
    ← ContinuousLinearMap.map_smul_of_tower] at hc
  exact pair_separates hh hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Law
end
