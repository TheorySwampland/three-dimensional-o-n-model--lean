module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Sharp.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Corner.Margin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The Euclidean low-energy band gives a three-variable analytic tube for entire-plane readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Corner

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Rotation
open NonGaussian (betaChi)
open Light.Plane (Whole forward)
open Recovery.Plane.Cone (spatial spatial_forward)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {p R : ℝ} {K H : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Triple := ℂ × ℂ × ℂ

structure Tube (p : ℝ) (F : Triple → ℂ) : Prop where
  entire : Differentiable ℂ F
  bound : ∀ z w s : ℂ, Room p z w s → ‖F (z,w,s)‖ ≤ 1

private theorem euclidean (s w x y : ℝ) :
    -(s*x+w*y) ≤ Real.sqrt (w^2+s^2) * Real.sqrt (x^2+y^2) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg (s*y-w*x)])

variable (D : Cone.Modes K 3 R) (π : Cone.Rep K H)

def wave (u : Triple) : H →L[ℂ] H :=
  D.transfer π 0 (u.1/R) (u.2.2/R) (u.2.1/R)

theorem wave_entire : Differentiable ℂ (wave D π) := by
  intro u
  unfold wave
  apply D.differentiableAt_transfer π <;> fun_prop

theorem wave_bound (hR : 1 ≤ R) (hd : Sharp.Rapidity.Vector D (p-1))
    {z w s : ℂ} (h : Room p z w s) : ‖wave D π (z,w,s)‖ ≤ 1 := by
  have hr := zero_lt_one.trans_le hR
  refine (NonUnitalStarAlgHom.norm_apply_le π _).trans ?_
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun u => ?_
  change ‖Cone.multiplier R 0 (z/R) (s/R) (w/R) (D.energy u) (D.px u) (D.py u)‖ ≤ 1
  have h₁ := hd u
  rw [add_comm 1,sub_add_cancel] at h₁
  have hc : -(s.im*D.px u + w.im*D.py u) ≤ z.re * D.energy u := calc
    _ ≤ _ := euclidean _ _ _ _
    _ ≤ Real.sqrt (w.im^2+s.im^2) * (p*D.energy u) :=
      mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc,mul_comm _ p]
      exact mul_le_mul_of_nonneg_right h (D.lowP u).1
  have hz : (z/(R:ℂ)).re = z.re/R := by
    simp [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re]
  have hi (v : ℂ) : (v/(R:ℂ)).im = v.im/R := by
    simp [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im]
  rw [Cone.norm_multiplier,Real.exp_le_one_iff,neg_nonpos]
  simp only [Cone.time,Cone.space,Complex.cos_zero,Complex.sin_zero,mul_one,mul_zero,
    add_zero,sub_zero,hz,hi]
  apply mul_nonneg hr.le
  simp only [div_mul_eq_mul_div,← add_div]
  exact div_nonneg (by linarith only [hc]) hr.le

private theorem tube_of_modes (hR : 1 ≤ R) (hd : Sharp.Rapidity.Vector D (p-1))
    {x y : H} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    Tube p (fun u => inner ℂ x (wave D π u y)) where
  entire := (innerSL ℂ x).differentiable.comp
    ((ContinuousLinearMap.apply ℂ H y).differentiable.comp (wave_entire D π))
  bound _ _ _ h := (Sharp.Rapidity.operator_bound _ _ (wave_bound D π hR hd h)).trans
    ((mul_one _).le.trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy))

/-- A single strictly positive rate controls all endpoints and all integer shifts. -/
def Full (p η : ℝ) : Prop :=
  ∀ x y : Whole ν, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∃ F : Triple → ℂ, Tube p F ∧
      ∀ v : Site, 0 ≤ v 0 → ‖F (v 0,v 2,v 1) - inner ℂ x
        (spatial hν (Spectrum.across 0 v) (by simp) ((forward hν ^ (v 0).toNat) y))‖ ≤
        Real.exp (-(v 0:ℝ)*η)

theorem full (hp : 1 < p) : ∃ η : ℝ, 0 < η ∧ Full hν p η := by
  let L := Spectrum.Lattice.layer hν 0
  obtain ⟨I,hI⟩ := Sharp.embedding hν (Sharp.total ν) L
  obtain ⟨K,_,_,_,_,_,⟨J⟩⟩ := L.exists_joint
  have hj := J.axial hν (by decide : (1:Fin 3) ≠ 0)
  have hk := J.axial hν (by decide : (2:Fin 3) ≠ 0)
  obtain ⟨R,hR,hd⟩ := Sharp.Rapidity.vector J hν (sub_pos.mpr hp) hj hk
  have hcut := J.cut (by decide : (0:Fin 3) ≠ 1) (by decide : (0:Fin 3) ≠ 2)
    (by decide : (1:Fin 3) ≠ 2) hR hj hk
  let D := J.modes hR hj hk
  let π := J.repLow R
  refine ⟨R^(-(1/4:ℝ)),Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _,?_⟩
  intro x y hx hy
  have hx' : ‖I x‖ ≤ 1 := by rwa [I.norm_map]
  have hy' : ‖I y‖ ≤ 1 := by rwa [I.norm_map]
  refine ⟨_,tube_of_modes D π hR hd hx' hy',fun v hv => ?_⟩
  have hc := ((spatial_forward hν (Spectrum.across 0 v) (by simp)).pow_right (v 0).toNat).eq
  rw [← mul_apply_eq_comp,hc,mul_apply_eq_comp,← hI v hv x y,norm_sub_rev,
    ← inner_sub_right,← sub_apply]
  exact (Sharp.Rapidity.operator_bound _ _ (hcut.error v hv)).trans
    (mul_le_of_le_one_left (Real.exp_pos _).le ((mul_le_of_le_one_left (norm_nonneg _) hx').trans hy'))

end Corner

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
