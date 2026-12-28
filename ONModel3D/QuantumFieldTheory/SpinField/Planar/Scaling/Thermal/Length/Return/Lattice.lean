module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Row
import NonzeroQFT.EuclideanCutoff
import Mathlib.Tactic.FieldSimp

/-! The row-dependent state and the original variance multiplier are
retained in every link. A single temperature-uniform density estimate
controls the whole box at any fixed physical radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Filter NonGaussian StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Decay.Flat (mesh mesh_val mesh_vanishing)
open Reheat (profile observation distance distance_top)
open IntegerCharge.Growth.Price (Shape envelope)
open Collision.Ring (link reach spinUnit mem_box_reach_iff)
open Harmonic.Spatial (point unit unit_pos)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite tendsto_latticePoint_translationSite)
open scoped Topology

variable {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2} {r D c : ℝ}

theorem mesh_eq (j : ℕ) : mesh j = Harmonic.Magnetic.mesh j := Subtype.ext (mesh_val j)

theorem distance_eq (j : ℕ) (r : ℝ) : distance (mesh j) r = reach j r := by
  rw [distance,reach,div_eq_mul_inv,mesh_val]
  rfl

theorem spinUnit_eq (β : Band) (j : ℕ) :
    spinUnit (rowUnit β) j = (rowUnit β (mesh j)).val := by rw [mesh_eq]; rfl

theorem position_eq (j : ℕ) (i : Site) : Stress.position (mesh j) i = point j i := by
  rw [mesh_eq]
  rfl

theorem lattice_axis (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P) (hr : 0 < r) :
    Tendsto (fun n => spinUnit (rowUnit (b n)) (u n)^2 *
      Threshold.axial (XY.freeState (b n)) (reach (u n) r)) atTop (𝓝 (profile P r)) := by
  have ht := observation_limit hu hl hr
  simp only [observation,distance_eq,← spinUnit_eq] at ht
  exact ht

theorem lattice_edge (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    (hs : Shape (profile P)) (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ i j : Site, r ≤ dist (point (u n) i) (point (u n) j) →
      link (XY.freeState (b n)) (rowUnit (b n)) (u n) i j ≤ 8 * envelope (profile P) r := by
  have hh : profile P (r/2) ≤ 4 * envelope (profile P) r := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (half_pos hr))).mp
    exact (hs.point_le (half_pos hr) (half_le_self hr.le)).trans_eq (by ring)
  have ht : profile P (r/2) < 8 * envelope (profile P) r := by
    linarith only [hh,hs.envelope_pos hr]
  filter_upwards [(lattice_axis hu hl (half_pos hr)).eventually_le_const ht] with n hn i j hij
  have hm : i - j ∉ box (reach (u n) (r/2)) := by
    rw [mem_box_reach_iff (half_pos hr).le]
    exact not_le.mpr ((half_lt_self hr).trans_le hij)
  obtain ⟨k,hk⟩ : ∃ k, reach (u n) (r/2) < ((i-j) k).natAbs := by
    by_contra! h
    exact hm (Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr (by specialize h k; omega))
  have ha := (Active.band (b n)).regular
  exact (mul_le_mul_of_nonneg_left ((ha.le_axial (i-j) k).trans (ha.axial_antitone hk.le))
    (sq_nonneg (spinUnit (rowUnit (b n)) (u n)))).trans hn

theorem lattice_box (hu : Tendsto u atTop atTop)
    (hv : Tendsto (fun i => (2 : ℝ)^(u i) * m (b i)) atTop (𝓝 0))
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    (hD : 0 < D) (hc : 0 < c) (hd : Density D c) (hs : Shape (profile P)) (hr : 0 < r) :
    ∀ᶠ n in atTop, unit (u n)^3 * spinUnit (rowUnit (b n)) (u n)^2 *
      boxSum (XY.freeState (b n)) (reach (u n) r) ≤ (2/c) * r^3 * envelope (profile P) r := by
  have hw := hv.const_mul r
  rw [mul_zero] at hw
  have hh := distance_top (mesh_vanishing hu) hr
  simp only [distance_eq] at hh
  have hp := hs.pos hr
  filter_upwards [hw.eventually_le_const hD, hh.eventually_ge_atTop 1,
    (lattice_axis hu hl hr).eventually_le_const (show profile P r < 2 * profile P r by linarith)]
    with n hn hn' ha
  let R := reach (u n) r
  let z := spinUnit (rowUnit (b n)) (u n)
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr hn'
  have he : (R : ℝ) ≤ r / unit (u n) := Nat.floor_le (div_pos hr (unit_pos _)).le
  have hm : (R : ℝ) * m (b n) ≤ D := by
    refine (mul_le_mul_of_nonneg_right he (m_nonneg (in_band (b n).property))).trans ?_
    rwa [unit,div_inv_eq_mul,mul_assoc]
  have ht := (mul_le_mul_of_nonneg_left (hd _ (b n).property R hn' hm) (sq_nonneg z)).trans ha
  have hb : z^2 * boxSum (XY.freeState (b n)) R ≤ (2/c) * (R:ℝ)^3 * profile P r := by
    change z^2 * (c * (boxSum (XY.freeState (b n)) R / (R:ℝ)^3)) ≤ 2 * profile P r at ht
    field_simp at ht ⊢
    linarith only [ht]
  calc
    _ = unit (u n)^3 * (z^2 * boxSum (XY.freeState (b n)) R) := by rw [mul_assoc]
    _ ≤ unit (u n)^3 * ((2/c) * (R:ℝ)^3 * profile P r) :=
      mul_le_mul_of_nonneg_left hb (pow_pos (unit_pos _) 3).le
    _ = (2/c) * ((R:ℝ) * unit (u n))^3 * profile P r := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos hR (unit_pos _)).le ((le_div_iff₀ (unit_pos _)).mp he) 3)
      (by positivity)) (hs.le_envelope hr) hp.le (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
