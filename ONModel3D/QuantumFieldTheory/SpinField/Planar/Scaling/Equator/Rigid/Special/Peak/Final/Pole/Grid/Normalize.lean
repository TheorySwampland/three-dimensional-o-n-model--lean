module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Normalize the two first variations to obtain a uniform estimate for the centered spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

variable {X : Observable}


def Z (ν : ProbabilityMeasure (SpinConfiguration 2)) (q : Site → ℝ) :=
  ∫ σ, tilt q σ ∂ν.toMeasure

def probe (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) : Observable :=
  fun σ => (amp ν t)⁻¹ * spin 0 σ

theorem positive_probe (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) :
    Positive ν (probe ν t) := by
  refine ⟨continuous_const.mul (continuous_spin_at _),fun n p => ?_⟩
  simp only [probe,mul_assoc,integral_const_mul]
  exact mul_nonneg (inv_nonneg.mpr (amp_pos ..).le) ((positive_spin hν 0).2 n p)

theorem probe_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) (ha : Local a) :
    pairing ν (probe ν t) (tilt a) = center ν t a * Z ν a := by
  simp only [pairing,probe,mul_assoc,integral_const_mul,center,reading,Pressure.tilted,Z]
  have hp := ha.pos ν
  field_simp

theorem one_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Site → ℝ) :
    pairing ν (fun _ => 1) (tilt a) = Z ν a := by simp only [pairing,one_mul,Z]

def slope (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) (q u : Site → ℝ) :=
  (center ν t q * readingSlope ν (fun _ => 1) q u - readingSlope ν (probe ν t) q u) / Z ν q

theorem Loss.center_bound (hν : IsFreeBoundaryState betaChi ν)
    {q u : Site → ℝ} {s r : ℝ} (l : Loss q a b u s r)
    (hB : 1 ≤ B) (hb : 0 ≤ b) (hx : center ν t (q+a) ≤ B)
    (hz : Z ν (q+a) ≤ 2 * Z ν q) :
    |center ν t b - (center ν t q + Grid.slope ν t q u * s)| ≤ charge B (B*2) * r^2 := by
  have hd : 0 < Z ν q := l.base.pos ν
  have hbp := zero_lt_one.trans_le hB
  have h₀ : Z ν (q+a) ≤ B*2*Z ν q := hz.trans (by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hB)
  have h₁ : center ν t (q+a) * Z ν (q+a) ≤ B*2*Z ν q := by
    rw [mul_assoc B]
    exact mul_le_mul hx hz ((l.base.add l.radius).pos ν).le hbp.le
  have hu (c : Site → ℝ) (hc : Local c) (h : 0 ≤ c) (he : c ≤ q) :
      |center ν t c| ≤ B := by
    have hnn : 0 ≤ center ν t c := div_nonneg (nonneg hν hc h _) (amp_pos ..).le
    rw [abs_of_nonneg hnn]
    exact (div_le_div_of_nonneg_right
      (Grid.mono hν hc (l.base.add l.radius) h (he.trans (le_add_of_nonneg_right l.extra)) 0)
      (amp_pos ν t).le).trans hx
  have hprobe := l.bounds (positive_probe hν t)
  have hone := l.bounds (positive_one hν)
  rw [probe_eq ν t l.current,probe_eq ν t l.base,probe_eq ν t (l.base.add l.radius)] at hprobe
  rw [one_eq,one_eq,one_eq] at hone
  have hr := l.small.1
  exact normalize (C := B*2) (s := s) (y := readingSlope ν (probe ν t) q u)
    (z := readingSlope ν (fun _ => 1) q u) hd (hu q l.base l.positive le_rfl) (hu b l.current hb l.mono)
    (by positivity) hr.le
    (hprobe.1.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    (hone.1.trans (mul_le_mul_of_nonneg_left h₀ (by positivity)))
    (hprobe.2.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)))
    (hone.2.trans (mul_le_mul_of_nonneg_left h₀ (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
