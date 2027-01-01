module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Perturb
import Mathlib.Tactic.Linarith

/-! Estimate a perturbed reading and its first-order remainder before normalization. -/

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


variable {q u : Site → ℝ} {s r : ℝ}

structure Loss (q a b u : Site → ℝ) (s r : ℝ) : Prop where
  base : Local q
  radius : Local a
  current : Local b
  slope : Local u
  positive : 0 ≤ q
  extra : 0 ≤ a
  mono : b ≤ q
  small : r ∈ Ioc (0:ℝ) 1
  step : q-b ≤ r • a
  residual : ∀ i, |((q-b)-s • u) i| ≤ r^2*a i

def readingSlope (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable)
    (q u : Site → ℝ) := pairing ν (fun σ => X σ * tilt q σ) (field u)

theorem Loss.difference (l : Loss q a b u s r) (h : Positive ν X) :
    |pairing ν X (tilt b) - (pairing ν X (tilt q) - readingSlope ν X q (q-b))| ≤
      r^2 * pairing ν X (tilt (q+a)) := by
  have hY := h.tilt_mul l.base l.positive
  have hl := l.base.sub l.current
  have hp := sub_nonneg.mpr l.mono
  have he := hY.perturb l.radius hl l.small hp l.step
  rw [tilt_pair ν X l.base (hl.smul (-1)),neg_one_smul,← sub_eq_add_neg,
    sub_sub_cancel,tilt_pair ν X l.base l.radius] at he
  exact he

theorem Loss.bounds (l : Loss q a b u s r) (h : Positive ν X) :
    |pairing ν X (tilt b) - pairing ν X (tilt q)| ≤ 2*r * pairing ν X (tilt (q+a)) ∧
    |pairing ν X (tilt b) - (pairing ν X (tilt q) - s * readingSlope ν X q u)| ≤
      2*r^2 * pairing ν X (tilt (q+a)) := by
  have hY := h.tilt_mul l.base l.positive
  have hl := l.base.sub l.current
  have hm := l.difference h
  constructor
  · have hd := hY.field_bound l.radius hl l.extra l.small.1.le fun i => by
      rw [abs_of_nonneg ((sub_nonneg.mpr l.mono : 0 ≤ q-b) i)]
      exact l.step i
    rw [tilt_pair ν X l.base l.radius] at hd
    have hq : 0 ≤ pairing ν X (tilt (q+a)) :=
      (h.tilt_mul (l.base.add l.radius) (add_nonneg l.positive l.extra)).total
    have he := mul_le_mul_of_nonneg_right (show r^2 ≤ r by rw [sq]; exact mul_le_of_le_one_right l.small.1.le l.small.2) hq
    unfold readingSlope at hm
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hm).1,(abs_le.mp hd).2,he],
      by linarith only [(abs_le.mp hm).2,(abs_le.mp hd).1,he]⟩
  · have hd := hY.field_bound l.radius (hl.sub (l.slope.smul s)) l.extra (sq_nonneg r) l.residual
    rw [tilt_pair ν X l.base l.radius,pairing_field_sub hY.1 hl (l.slope.smul s),
      pairing_field_smul] at hd
    unfold readingSlope at hm ⊢
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hm).1,(abs_le.mp hd).2],
      by linarith only [(abs_le.mp hm).2,(abs_le.mp hd).1]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
