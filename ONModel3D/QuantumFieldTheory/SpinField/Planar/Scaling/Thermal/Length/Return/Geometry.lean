module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Orthogonal
import Mathlib.Tactic.FieldSimp

/-! The two axial exponents available before the exclusion of long
intervals. The upper exponent on the covariance is exactly three
halves. All constants are chosen before taking the realization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Filter StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Critical.Drop (axial)
open Decay.Flat (mesh mesh_val mesh_vanishing)
open Reheat (profile observation distance distance_limit distance_top)
open scoped Topology

variable {D c x y : ℝ} {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2}

theorem lattice_growth (hc : 0 < c) (hd : Density D c) (h : Meeting D) (hg : WindowGap D) :
    ∃ η a A : ℝ, 0 < η ∧ 0 < a ∧ 0 < A ∧
      ∀ (β : Band) (l L : ℕ), 1 ≤ l → l ≤ L → (L : ℝ) * m β ≤ D →
        a * ((L : ℝ) / l) ^ (1 + η) * axial (XY.freeState β) L ≤ axial (XY.freeState β) l ∧
        axial (XY.freeState β) l ≤ A * ((L : ℝ) / l) ^ (3 / 2 : ℝ) * axial (XY.freeState β) L := by
  obtain ⟨M,_,hcomp⟩ := h.comparison hc hd
  obtain ⟨B,hB⟩ := h.three_halves hc hd hcomp
  obtain ⟨δ,Z,hδ,hZ⟩ := upper_of_gap hg
  let η := min δ 1
  have hu : Upper D (2-η) Z := by
    intro β hb i j hij hw
    exact (hZ β hb i j hij hw).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left ..) _)
        (sub_nonneg.mpr (Nat.cast_le.mpr hij))) _)
  obtain ⟨d,hd',C,hC,he⟩ := transfer (by norm_num)
    (by linarith only [show η ≤ 1 from min_le_right ..]) hB hu
  have hp := pointDecayConstant_pos
  refine ⟨η,(pointDecayConstant * C / c)⁻¹,pointDecayConstant * d⁻¹ / c,
    lt_min hδ one_pos,by positivity,by positivity,?_⟩
  intro β l L hl hlL hm
  have hb := in_band β.property
  have hν := free_regular hb
  have hL := hl.trans hlL
  have hx : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hy : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  obtain ⟨h₁,h₂⟩ := he β β.property l L hl hlL hm
  have hlo := hd β β.property l hl (window_mono hb hlL hm)
  have hhi := hd β β.property L hL hm
  have ht := Record.Axis.axial_of_ratio hν hL hl hC hc hlo
    ((div_le_iff₀ (positive hb l)).mpr h₂)
  rw [show (3:ℝ) - (2-η) = 1+η by ring, show (l:ℝ)/L = ((L:ℝ)/l)⁻¹ by rw [inv_div],
    Real.inv_rpow (by positivity), mul_right_comm, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)] at ht
  constructor
  · rw [mul_assoc, inv_mul_le_iff₀ (by positivity), mul_comm (((L:ℝ)/l)^(1+η))]
    exact ht
  have hr : X β l / X β L ≤ d⁻¹ * ((l:ℝ) / L)^(3/2:ℝ) := by
    rw [div_le_iff₀ (positive hb L), show (l:ℝ) / L = ((L:ℝ) / l)⁻¹ by rw [inv_div],
      Real.inv_rpow (by positivity), ← mul_inv, le_inv_mul_iff₀ (by positivity)]
    exact h₁
  have ht' := Record.Axis.axial_of_ratio hν hl hL (inv_pos.mpr hd') hc hhi hr
  rwa [show (3:ℝ) - 3/2 = 3/2 by ring] at ht'

theorem observation_limit (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P) (hx : 0 < x) :
    Tendsto (fun i => observation (b i) (mesh (u i)) (rowUnit (b i) (mesh (u i))) x)
      atTop (𝓝 (profile P x)) := by
  have hX : (Pi.single 0 x : Point 2) ≠ 0 := fun h₀ =>
    hx.ne' (by simpa using congrFun h₀ 0)
  exact point_limit hu hl hX (Reheat.position_axis (y := fun i => distance (mesh (u i)) x)
    (distance_limit (mesh_vanishing hu) hx))

theorem Origin.antitone (h : Origin D P) (hx : 0 < x) (hxy : x ≤ y) :
    profile P y ≤ profile P x := by
  obtain ⟨b,u,hu,_,_,hl⟩ := h
  refine le_of_tendsto_of_tendsto (observation_limit hu hl (hx.trans_le hxy))
    (observation_limit hu hl hx) (Eventually.of_forall fun i => ?_)
  exact mul_le_mul_of_nonneg_left ((free_regular (in_band (b i).property)).axial_antitone
    (Nat.floor_mono (mul_le_mul_of_nonneg_right hxy (inv_pos.mpr (mesh (u i)).property).le)))
    (sq_nonneg _)

theorem Origin.profile_one (h : Origin D P) (hd : Density D c) : c ≤ profile P 1 := by
  obtain ⟨b,u,hu,hw,_,hl⟩ := h
  exact ge_of_tendsto' (rateAt_limit (v := u) hu hl one_pos
    (Eventually.of_forall fun _ => (one_mul _).symm)) fun i => rateAt_one hd (hw i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
