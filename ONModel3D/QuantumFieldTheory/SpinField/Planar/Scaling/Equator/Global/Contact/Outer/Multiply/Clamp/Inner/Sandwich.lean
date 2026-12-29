module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Observation

/-! The local entries in the conditional coefficient are the same Gram
entries as in the controlled clamp sandwich. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner

open Matrix MeasureTheory InnerProductSpace
open Plane.Bridge (Config)
open scoped Matrix.Norms.L2Operator

variable {X U Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq I]

def decorated (T : Matrix X X ℂ) (f h : X × U → ℂ) (u : U) : Matrix X X ℂ :=
  diagonal (fun x => star (f (x,u))) * T * diagonal (fun x => h (x,u))

theorem coreCoefficient_eq_gram (p : Table X U Y Z) (a : X × U → I)
    (T : Matrix X X ℂ) (f h : X × U → ℂ) (u : U) (i j : I) :
    let W := (Clamp.wave (conditional p u) (fun x => a (x,u))).map Complex.ofReal
    coreCoefficient p a T f h u i j = (Wᵀ * decorated T f h u * W) i j := by
  let W := (Clamp.wave (conditional p u) (fun x => a (x,u))).map Complex.ofReal
  have hstar (x : X) (l : I) : star (W x l) = W x l := Complex.conj_ofReal _
  have hw (x : X) (l : I) : W x l =
      (Real.sqrt (conditional p u x) : ℂ) * (Redraw.flag l (a (x,u)) : ℂ) := by
    simp only [W,Matrix.map_apply,Clamp.wave_apply,Redraw.flag]
    split_ifs <;> simp
  have hv (h : X × U → ℂ) (x : X) (l : I) : coreVector p a h u l x = h (x,u) * W x l := by
    rw [hw]
    change h (x,u) * _ * _ = _
    rw [mul_assoc]
  change form T (coreVector p a f u i) (coreVector p a h u j) = (Wᵀ * decorated T f h u * W) i j
  rw [Matrix.mul_assoc]
  simp only [form,PiLp.inner_apply,RCLike.inner_apply,ofLp_toEuclideanCLM,
    Matrix.mulVec_apply_eq_sum,Matrix.mul_apply,Matrix.transpose_apply,hv]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [decorated,Matrix.mul_diagonal,Matrix.diagonal_mul,map_mul]
  rw [show (starRingEnd ℂ) (W x i) = W x i from hstar x i]
  change T x y * (h (y,u) * W y j) * (star (f (x,u)) * W x i) = _
  ring

theorem coreCoefficient_eq_clampCoefficient {p : Table X U Y Z} (hp : ∀ w s, 0 ≤ p w s)
    (a : X × U → I) {r : ℝ} (hr : 0 < r) (T : Matrix X X ℂ)
    (f h : X × U → ℂ) (u : U) (i j : I) :
    coreCoefficient p a T f h u i j =
      clampCoefficient (conditional p) a r (decorated T f h) u i j *
        (Reset.labelMass (row p) a u i + r : ℝ) * (Reset.labelMass (row p) a u j + r : ℝ) := by
  let α (l : I) := ((Reset.labelMass (row p) a u l + r : ℝ) : ℂ)
  have hα (l : I) : α l ≠ 0 := Complex.ofReal_ne_zero.mpr
    (add_pos_of_nonneg_of_pos (Reset.labelMass_nonneg (fun w => Finset.sum_nonneg fun s _ => hp w s) a u l) hr).ne'
  rw [coreCoefficient_eq_gram]
  change _ = (((_ / α i : ℂ) / α j) * α i * α j)
  field_simp [hα i,hα j]

variable [Fintype U] [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSingletonClass X] [MeasurableSingletonClass U]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z]

omit [Fintype U] [MeasurableSingletonClass U] in
theorem joint_coreCoefficient (ν : ProbabilityMeasure Config) {q : Config → X × U}
    (hq : Measurable q) {g : Config → Y × Z} (hg : Measurable g) (a : X × U → I)
    {r : ℝ} (hr : 0 < r) (T : Matrix X X ℂ) (f h : X × U → ℂ) (u : U) (i j : I) :
    let p := Clamp.joint ν.toMeasure q g
    let m := Clamp.kernel ν.toMeasure q
    coreCoefficient p a T f h u i j =
      clampCoefficient m a r (decorated T f h) u i j *
        (Clamp.mass (m u) (fun x => a (x,u)) i + r : ℝ) *
        (Clamp.mass (m u) (fun x => a (x,u)) j + r : ℝ) := by
  let p := Clamp.joint ν.toMeasure q g
  have hp : ∀ w s, 0 ≤ p w s := fun _ _ => measureReal_nonneg
  dsimp only
  rw [coreCoefficient_eq_clampCoefficient hp a hr]
  change clampCoefficient (conditional p) a r (decorated T f h) u i j *
      (Clamp.mass (conditional p u) (fun x => a (x,u)) i + r : ℝ) *
      (Clamp.mass (conditional p u) (fun x => a (x,u)) j + r : ℝ) = _
  rw [show conditional p = Clamp.kernel ν.toMeasure q from Clamp.kernel_eq ν.toMeasure hq hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner
end
