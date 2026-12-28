module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration.Proportional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor.Unique

/-! Sharp critical domination identifies the absolute normalization
of two proportional hot pair kernels. Thus a local relative comparison
at just one even order supplies the common pair used by descent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Equator.Rigid (line)
open Reheat (profile kernel)
open Reheat.Sparse (Compare Multiple observes)
open Anchor (band mesh tracks reconstructs)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ}
    {t η d : ℝ} {u v : ℕ → ℕ} {P Q R : FieldLaw 2} {m : ℕ}

theorem Sharp.le (hP : Sharp P Q) (hR : Sharp R Q) (hd : 0 < d)
    (hc : ∀ X : Point 2, X ≠ 0 → 0 < kernel Q X)
    (he : ∀ X : Point 2, X ≠ 0 → kernel P X = d * kernel R X) : 1 ≤ d := by
  by_contra! h
  obtain ⟨X,hX,hk⟩ := hP.approach _ (half_pos (sub_pos.mpr h))
  rw [he X hX] at hk
  have hh := le_of_mul_le_mul_right (hk.trans (mul_le_mul_of_nonneg_left
    (hR.upper X hX) hd.le)) (hc X hX)
  linarith only [hh,h]

theorem Sharp.calibrate (hP : Sharp P Q) (hR : Sharp R Q)
    (hc : ∀ X : Point 2, X ≠ 0 → 0 < kernel Q X)
    (hp : 0 < profile P 1) (hr : 0 < profile R 1)
    (h : Multiple (Equator.Magnetic.kernel P) (Equator.Magnetic.kernel R) 2 d) :
    profile P 1 = profile R 1 := by
  have he (X : Point 2) (hX : X ≠ 0) : kernel P X = d * kernel R X := by
    have hi : Function.Injective (![0,X] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hX.symm
    rw [pair P hX,pair R hX]
    erw [h ![0,0] _ hi,mul_left_comm]
    rfl
  have hu : profile P 1 = d * profile R 1 := he (axisPoint 1) (axis_ne one_pos)
  have hd := pos_of_mul_pos_left (hp.trans_eq hu) hr.le
  have hl := hP.le hR hd hc he
  have hv := hR.le hP (inv_pos.mpr hd) hc (fun X hX => by
    rw [he X hX,inv_mul_cancel_left₀ hd.ne'])
  have hd' := hl.antisymm ((one_le_inv₀ hd).mp hv)
  rwa [← hd',one_mul] at hu

theorem calibrate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hg : Equator.Rigid.Growth ν η)
    (hT : Tendsto T atTop atTop) (ht : 0 ≤ t)
    (h : HeatedLimit ν S p T t u Q P) (h' : HeatedLimit ν S p T t v Q R)
    (hP : Sharp P Q) (hR : Sharp R Q) (h₁ : 0 < profile P 1) (h₂ : 0 < profile R 1)
    (hm : 1 ≤ m) (hcmp : Compare (band T t u) (mesh u h.pos) (band T t v) (mesh v h'.pos) m) :
    profile P 1 = profile R 1 := by
  have hi : Function.Injective (![axisPoint 1,0] : Config 2 2) :=
    Matrix.injective_pair_iff_ne.mpr (axis_ne one_pos)
  have hu : line P 1 ≠ 0 := (pos_of_mul_pos_right
    (h₁.trans_eq (Reheat.Axis.component P one_pos)) zero_le_two).ne'
  have hv : line R 1 ≠ 0 := (pos_of_mul_pos_right
    (h₂.trans_eq (Reheat.Axis.component R one_pos)) zero_le_two).ne'
  obtain ⟨_,_,hr,hk,hk'⟩ := reconstructs hS hT ht h hi hu
  obtain ⟨_,_,ht',hl,hl'⟩ := reconstructs hS hT ht h' hi hv
  obtain ⟨W,hw,hd⟩ := hcmp
  obtain ⟨_,he⟩ := proportional hr hk ht' hl hi (a := ![0,0]) hu hv
    (tracks hS hT ht h hν hp) (tracks hS hT ht h' hν hp) hk' hl' hd
    (observes _ _ _ m) (observes _ _ _ m) hw hm
  exact hP.calibrate hR (fun _ => critical hν hS hp hg h.cluster) h₁ h₂ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration
