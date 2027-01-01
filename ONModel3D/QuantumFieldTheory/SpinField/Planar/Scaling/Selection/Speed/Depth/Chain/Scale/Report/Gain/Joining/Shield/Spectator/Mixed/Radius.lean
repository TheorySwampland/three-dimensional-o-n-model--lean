module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Axial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Select the integer wall at a fraction of the current separation. Clamp only its price at one step, keeping the actual radius zero at collisions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric StatisticalMechanics
open Equator.Rigid (axialUnit axialUnit_exact normalizedKernel normalizedLaw Measured Growth)
open Thermal.Dose (arm)
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous
  hole hole_subset)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable integral_gibbsAverage_mul coordinate_bounded)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open NonGaussian.Threshold (axial axial_pos)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ρ R Δ : ℝ} {n : ℕ}
    {O : Set (Point 2)} {Y : Field 2 → ℝ} {a b : Spacing} {u : Site} {d : Fin 2}

variable {r : ℕ} {t C K : ℝ}

def cut (a : Spacing) (t : ℝ) : ℕ := ⌊t / a.val⌋₊

theorem cut_le (a : Spacing) (ht : 0 ≤ t) : a.val * cut a t ≤ t :=
  (le_div_iff₀' a.property).mp (Nat.floor_le (div_nonneg ht a.property.le))

theorem cut_mesh (ha : a.val ≤ 1) (ht : t ≤ 1) : cut a t ≤ meshRadius a := by
  rw [meshRadius_eq_floor ha]
  exact Nat.floor_mono ((div_le_div_of_nonneg_right ht a.property.le).trans_eq (one_div _))

theorem cut_floor (a : Spacing) (t : ℝ) : t < a.val * (cut a t + (1:ℝ)) :=
  (div_lt_iff₀' a.property).mp (Nat.lt_floor_add_one _)

theorem cut_rate (ha : a.val ≤ 1) :
    t * ((meshRadius a:ℝ) / (max 1 (cut a t):ℕ)) ≤ 2 := by
  have h₁ : (1:ℝ) ≤ max (1:ℝ) (cut a t) := le_max_left _ _
  have h₂ : (cut a t:ℝ) ≤ max (1:ℝ) (cut a t) := le_max_right _ _
  have hh : (0:ℝ) < ((max 1 (cut a t):ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← mul_div_assoc,div_le_iff₀ hh,Nat.cast_max,Nat.cast_one]
  have hc := mul_le_mul_of_nonneg_right (cut_floor a t).le (Nat.cast_nonneg (α := ℝ) (meshRadius a))
  rw [mul_right_comm] at hc
  refine hc.trans ((mul_le_of_le_one_left (by positivity) (mesh_small a ha)).trans ?_)
  linarith only [h₁,h₂]

def shade (r : ℕ) (x : Site) (i : Fin 2) (σ : Ω) :=
  if 5 ≤ r then face r x i σ else (σ x).val i

theorem shade_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K > (0:ℝ), ∀ r : ℕ, ∀ x i σ,
      (axialUnit hν (inverseIndex (max 1 r) (by omega))).val * |shade r x i σ| ≤ K := by
  obtain ⟨K,hK,h⟩ := Zoom.axial_arm hν
  let g (r : ℕ) := (axialUnit hν (inverseIndex (max 1 r) (by omega))).val
  let T := ∑ r ∈ Finset.range 5, g r
  have hp (r) : 0 < g r := (axialUnit hν _).property
  refine ⟨max K T,hK.trans_le (le_max_left ..),?_⟩
  intro r x i σ
  by_cases hr : 5 ≤ r
  · rw [shade,ite_eq_left hr]
    let a := inverseIndex (max 1 r) (by omega)
    have he : meshRadius a = r := (index_mesh _ _).trans (max_eq_right (by omega))
    have ha := h a (by omega)
    rw [he] at ha
    exact (mul_le_mul_of_nonneg_left (face_bound r x i σ)
      (axialUnit hν a).property.le).trans (ha.trans (le_max_left ..))
  rw [shade,ite_eq_right hr]
  have hh : |(σ x).val i| ≤ 1 := (Real.norm_eq_abs _).symm.trans_le
    ((PiLp.norm_apply_le _ _).trans_eq (norm_eq_of_mem_sphere _))
  refine (mul_le_of_le_one_right (hp r).le hh).trans (le_trans ?_ (le_max_right K T))
  exact Finset.single_le_sum (f := g) (fun j _ => (hp j).le) (Finset.mem_range.mpr (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end
