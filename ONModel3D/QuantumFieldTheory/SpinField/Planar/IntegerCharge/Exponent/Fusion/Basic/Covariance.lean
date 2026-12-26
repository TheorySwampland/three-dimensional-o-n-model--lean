module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Meet
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Motion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Scale

/-! The fused reflection norm at time one half fixes the normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

open Critical Critical.Interaction Scaling NonGaussian Filter QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom
open scoped Topology ComplexConjugate

open Harmonic.Pair (axisPoint)

variable {A : Spin} {α Δ : ℝ} {K : Kernel}

def two (x y : Point 2) : Word := ⟨0,2,Fin.elim0,![.plus,.minus],Fin.elim0,![x,y]⟩

theorem two_separated {x y : Point 2} (h : x ≠ y) : (two x y).Separated := by
  unfold two
  refine Fin.append_injective_iff.mpr ⟨Function.injective_of_subsingleton _, ?_,
    fun i => Fin.elim0 i⟩
  change Function.Injective ![x,y]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h, h.symm]

private def e := axisPoint (1/2)

private def half : Word := ⟨0,1,Fin.elim0,![.minus],Fin.elim0,![e]⟩

private theorem half_positive : half.Positive := by
  unfold half
  refine ⟨Fin.append_injective_iff.mpr ⟨Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i, ?_⟩
  change ∀ i : Fin 1, 0 < (![e] i) 0
  intro i
  fin_cases i
  norm_num [e,axisPoint]

private theorem half_pair : meetWord half half = two (-e) e := by
  have he : QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 e = -e := by
    funext i
    by_cases hi : i = 0 <;>
      simp [QFTInfra.OsterwalderSchraderAxiom.timeReflection,e,axisPoint,hi]
  unfold meetWord half two
  congr 1
  · exact funext fun i => Fin.elim0 i
  · funext j
    fin_cases j <;> rfl
  · exact funext fun i => Fin.elim0 i
  · funext j
    fin_cases j
    · exact he
    · rfl

private theorem two_value (hl : PairLimit A α K) (hs : SpinRule A Δ)
    {x y : Point 2} (hxy : x ≠ y) :
    K (two x y) = ↑(radius (x-y) ^ (-2 * (2 * Δ + α))) * K (two (-e) e) := by
  let t := radius (x-y)
  have ht : 0 < t := Collision.radius_pos (sub_ne_zero.mpr hxy)
  obtain ⟨Q,hQ,h⟩ := Harmonic.Magnetic.axis (y-x)
  have ha : Harmonic.Magnetic.length (y-x) = t := by
    rw [← Collision.radius_eq_length, ← neg_sub x y]
    simp only [radius,t,Pi.neg_apply,neg_sq]
  have hb : axisPoint t = t • e + t • e := by
    funext i
    by_cases hi : i = 0 <;> simp [axisPoint,e,hi]
    ring
  rw [ha,hb,Matrix.mulVec_sub] at h
  let b := -(Q.mulVec x) - t • e
  have hx : Q.mulVec x + b = t • (-e) := by rw [smul_neg]; unfold b; abel
  have hy : Q.mulVec y + b = t • e := by
    calc
      _ = (Q.mulVec y - Q.mulVec x) - t • e := by unfold b; abel
      _ = _ := by rw [h,add_sub_cancel_right]
  have hu : (two (-e) e).Separated := half_pair ▸ separated_meet half_positive half_positive
  have ht' : t ^ (-((two (-e) e).n * Δ + (two (-e) e).m * (2 * Δ + α))) =
      radius (x-y) ^ (-2 * (2 * Δ + α)) := by norm_num [two,t,neg_mul]
  rw [← euclidean hl hs _ (two_separated hxy) Q hQ b, ← ht', ← scaling hl hs _ hu t ht]
  apply congrArg K
  unfold two
  congr 1
  · exact funext fun i => Fin.elim0 i
  · funext j
    fin_cases j
    · exact hx
    · exact hy

theorem covariance (hl : PairLimit A α K) (hs : SpinRule A Δ) (hp : Positive K)
    (hg : StrongFusion K α) : ∃ c : ℝ, 0 < c ∧ ∀ x y : Point 2, x ≠ y →
      K (two x y) = ↑(c * radius (x-y) ^ (-2 * (2 * Δ + α))) := by
  have hi : (gram K half half).im = 0 := by
    simpa using (hp 1 (fun _ => half) (fun _ => 1) (fun _ => half_positive)).1
  have he : K (two (-e) e) = ((gram K half half).re : ℂ) := by
    rw [← half_pair]
    exact Complex.ext rfl hi
  refine ⟨_, (hg half half_positive).1, fun x y hxy => ?_⟩
  rw [two_value hl hs hxy, he, Complex.ofReal_mul, mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic
end
