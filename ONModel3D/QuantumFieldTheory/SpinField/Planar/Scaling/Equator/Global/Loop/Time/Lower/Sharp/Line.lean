module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Sharp.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Sharp.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Sharp.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Transfer sharp axial analytic strips to the entire time-zero Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Sharp

open Set Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Light.Plane (Whole forward)
open Recovery.Plane.Cone (spatial spatial_forward)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {ε η R g H : ℝ}

/-- Axial analytic interpolation with a common error rate on the plane. -/
def Line (ε η : ℝ) : Prop :=
  ∀ k : ℕ, ∀ x y : Whole ν, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, (1+ε)*|z.im| ≤ k → ‖f z‖ ≤ 1) ∧
      ∀ j : ℤ, ‖f j - inner ℂ x
        (spatial hν (Pi.single (1:Fin 3) j) (by simp) ((forward hν ^ k) y))‖ ≤
          Real.exp (-(k:ℝ)*η)

theorem line (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧ Line hν ε η := by
  let L := Stress.Fixed.Construction.Mesh.Rotation.Spectrum.Lattice.layer hν 0
  obtain ⟨J,hJ⟩ := embedding hν (total ν) L
  obtain ⟨η,hη,h⟩ := coefficient L hν hε
  refine ⟨η,hη,?_⟩
  intro k x y hx hy
  obtain ⟨f,hf,hb,he⟩ := h k (J x) (J y) (by rwa [J.norm_map]) (by rwa [J.norm_map])
  refine ⟨f,hf,hb,fun j => ?_⟩
  have ht := hJ (displacement k j) (by simp) x y
  simp only [displacement_time,Int.toNat_natCast,displacement_space] at ht
  have hc := ((spatial_forward hν (Pi.single (1:Fin 3) j) (by simp)).pow_right k).eq
  have h₁ := he j
  rw [ht,← mul_apply_eq_comp,← hc,mul_apply_eq_comp] at h₁
  exact h₁

theorem strip (h : Line hν ε η) (hε : 0 < ε) (hη : 0 < η)
    (hR : 0 < R) (hH : (1+ε)*H ≤ g) {k : ℕ} (hk : 2*g*R ≤ (k:ℝ))
    {x y : Whole ν} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, |z.im| ≤ H → ‖f z‖ ≤ 1) ∧
      ∀ j : ℤ, ‖f (((j:ℝ)*R⁻¹:ℝ):ℂ) - inner ℂ x
        (spatial hν (Pi.single (1:Fin 3) (-2*j)) (by simp) ((forward hν ^ k) y))‖ ≤
          Real.exp (-(2*g*η)*R) := by
  obtain ⟨f,hf,hb,he⟩ := h k x y hx hy
  refine ⟨fun z => f (((-2*R:ℝ):ℂ)*z),
    hf.comp (differentiable_const _ |>.mul differentiable_id),fun z hz => ?_,fun j => ?_⟩
  · apply hb
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,
      neg_mul,abs_neg,abs_of_pos (by positivity : 0 < 2*R)]
    calc
      _ = 2*((1+ε)*|z.im|)*R := by ring
      _ ≤ 2*g*R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hz (by positivity)).trans hH)
          (by norm_num)) hR.le
      _ ≤ k := hk
  · have hj : ((-2*R:ℝ):ℂ) * (((j:ℝ)*R⁻¹:ℝ):ℂ) = ((-2*j:ℤ):ℂ) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
    simp only [hj]
    apply (he _).trans
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hk hη.le]

end Sharp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
