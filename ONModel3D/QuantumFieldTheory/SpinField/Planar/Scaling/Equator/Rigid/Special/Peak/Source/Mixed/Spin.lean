module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Magnetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every magnetic leg uses the same absolute unit as the tilted
lattice source. The rounding of the physical length costs one fixed
constant, independent of the chosen wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Selection.Observation.Estimate.Single (spin)
open Equator.Quiet.Profile (amp amp_pos)
open Peak.Wall (terminal tendsto_terminal)
open Critical.Interaction hiding radius

def magnetic (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) (k : Fin 2) :=
  (amp ν t)⁻¹ • spin k

theorem magnetic_bounded (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) (k : Fin 2) :
    IsBoundedObservable (magnetic ν t k) :=
  (coordinate_bounded 0 k).smul _

theorem magnetic_supported (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ)
    (k : Fin 2) (b : ℕ) : DependsOn (magnetic ν t k) (box b : Set Site) := by
  intro σ τ h
  simp only [magnetic, Pi.smul_apply, spin, h 0 (mem_box_norm.mpr (by simp))]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}

theorem magnetic_price (hν : IsFreeBoundaryState betaChi ν) :
    ∃ β ∈ Ioo (1/2 : ℝ) (3/4), ∃ B > 0, ∀ {t : ℕ → ℝ}, Tendsto t u atTop →
      ∀ k : Fin 2, ∀ r ∈ Ioc (0 : ℝ) 1,
        Priced ↑u (fun j => ⌊r * terminal (t j)⌋₊)
          (fun j => magnetic ν (t j) k) (B * r ^ (-β)) := by
  obtain ⟨E⟩ := Equator.Quiet.Profile.Count.estimate hν
  obtain ⟨β, hβ, K, hK, he⟩ := Equator.Quiet.Profile.Count.outer_leg hν
  have hE := E.positive
  refine ⟨β, hβ, E.B * K * (1/2 : ℝ)^(-β), by positivity, ?_⟩
  intro t ht k r hr
  have hp := hr.1
  have hl := (tendsto_nat_floor_div_atTop.comp (tendsto_exp_atTop.comp ht)).const_mul r
  rw [mul_one] at hl
  have hg := (tendsto_natCast_atTop_atTop.comp (tendsto_terminal.comp ht)).const_mul_atTop hp
  filter_upwards [ht.eventually_ge_atTop 0, hl.eventually_const_le (half_lt_self hp),
    hg.eventually_ge_atTop 1] with j ht' hj hq
  change r / 2 ≤ wallRatio r (t j) at hj
  change 1 ≤ r * terminal (t j) at hq
  have hᵥ : wallRatio r (t j) ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨(half_pos hp).trans_le hj, le_trans ?_ hr.2⟩
    exact mul_le_of_le_one_right hp.le ((div_le_one (exp_pos _)).mpr
      (Nat.floor_le (exp_pos _).le))
  have hu := he (t j) ht' _ hᵥ (by rwa [wallRatio_scale])
  rw [wallRatio_scale] at hu
  have hh : wallRatio r (t j) ^ (-β) ≤ (1/2 : ℝ) ^ (-β) * r ^ (-β) := by
    rw [← Real.mul_rpow (by norm_num) hp.le, one_div, inv_mul_eq_div]
    exact Real.rpow_le_rpow_of_nonpos (half_pos hp) hj (by linarith only [hβ.1])
  refine ⟨magnetic_bounded .., magnetic_supported .., ?_⟩
  have ha := amp_pos ν (t j)
  rw [magnetic, prediction_smul, abs_of_pos (inv_pos.mpr ha)]
  have hb := E.predict ⌊r * terminal (t j)⌋₊ (Nat.le_floor (by simpa using hq)) k
  have hc := hu.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  exact (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hc hE.le))
    (inv_pos.mpr ha).le).trans_eq (by field_simp)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
