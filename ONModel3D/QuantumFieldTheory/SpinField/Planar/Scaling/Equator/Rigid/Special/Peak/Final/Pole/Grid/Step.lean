module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Area
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the relative expansion within the support of the compact source. -/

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


open QFTInfra.Foundation (radius)
variable {A R s : ℝ}

def speed (C B : ℝ) := C*(1000*B)

theorem one_le_speed (hC : 1 ≤ C) (hB : 1 ≤ B) : 1 ≤ speed C B :=
  one_le_mul_of_one_le_of_one_le hC (one_le_mul_of_one_le_of_one_le (by norm_num) hB)

theorem speed_factor (C : ℝ) (hB : 1 ≤ B) (hR : 1 ≤ R) (s : ℝ) :
    speed C B * R^5 * s * factor B R = C * (s*R^2) := by
  have hb := zero_lt_one.trans_le hB
  have hr := zero_lt_one.trans_le hR
  unfold speed factor
  field_simp

theorem Shape.step (hν : IsFreeBoundaryState betaChi ν) (g : Shape ν t A C)
    (hC : 1 ≤ C) (hR : 0 < R) (hs : 0 ≤ s) (hsmall : s*R^2 ≤ 1) (i : Site) :
    let q := coeff ν t (front hν t le_rfl hR)
    let b := coeff ν t (front hν t hs hR)
    (q-b) i ∈ Icc (0:ℝ) (C*(s*R^2)*q i) ∧
      |((q-b)-s • jet t A q) i| ≤ C*(s*R^2)^2*q i := by
  intro q b
  let v := radius (loc t i)^2/4
  have hv : 0 ≤ v := by unfold v; positivity
  have he : b i = gain ν t (1+s*v) * q i := curved_eq hν t hs hR i
  have hu : (q-b) i = (1-gain ν t (1+s*v)) * q i := by rw [Pi.sub_apply,he,sub_mul,one_mul]
  have hk : ((q-b)-s • jet t A q) i = (1-gain ν t (1+s*v)-A*(s*v)) * q i := by
    rw [Pi.sub_apply,hu,Pi.smul_apply,smul_eq_mul,jet]
    unfold v
    ring
  rw [hu,hk]
  by_cases hi : q i = 0
  · simp [hi]
  have hvR : v ≤ R^2 := by
    have he' : radius (loc t i) < 2*R := lt_of_not_ge fun hx => hi (by
      unfold q
      rw [coeff,front_zero hν le_rfl hR t hx,mul_zero])
    have hpow := pow_le_pow_left₀ (show 0 ≤ radius (loc t i) from sqrt_nonneg _) he'.le 2
    unfold v
    linarith only [hpow]
  have h₀ := mul_nonneg hs hv
  have h₁ := mul_le_mul_of_nonneg_left hvR hs
  have hc := zero_le_one.trans hC
  have hq : 0 ≤ q i := coeff_nonneg (front_window hν le_rfl hR t) _ _ i
  obtain ⟨⟨hlo,hhi⟩,hl⟩ := g _ ⟨h₀,h₁.trans hsmall⟩
  rw [abs_mul,abs_of_nonneg hq]
  exact ⟨⟨mul_nonneg hlo hq,mul_le_mul_of_nonneg_right
    (hhi.trans (mul_le_mul_of_nonneg_left h₁ hc)) hq⟩,mul_le_mul_of_nonneg_right
      (hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2) hc)) hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
