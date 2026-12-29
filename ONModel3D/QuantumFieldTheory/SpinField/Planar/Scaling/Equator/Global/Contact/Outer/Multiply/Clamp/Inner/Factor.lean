module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Label.Transfer

/-! Separated readouts leave bounded core matrix elements multiplied by
scalar forecasts at fixed ring and exterior coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner

open Finset Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator

variable {X U Y Z I : Type} [Fintype X] [Fintype U] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq U] [DecidableEq I]

def labelScale (p : Table X U Y Z) (a : X × U → I) (r : ℝ) (u : U) (s : Y × Z) (i : I) : ℝ :=
  Real.sqrt (labelGiven p a u s i / (Reset.labelMass (row p) a u i + r))

def coreVector (p : Table X U Y Z) (a : X × U → I) (f : X × U → ℂ) (u : U) (i : I) : EuclideanSpace ℂ X :=
  WithLp.toLp 2 fun x => f (x,u) * (Real.sqrt (conditional p u x) : ℂ) * (Redraw.flag i (a (x,u)) : ℂ)

def coreCoefficient (p : Table X U Y Z) (a : X × U → I) (T : Matrix X X ℂ)
    (f h : X × U → ℂ) (u : U) (i j : I) : ℂ :=
  form T (coreVector p a f u i) (coreVector p a h u j)

omit [Fintype U] [DecidableEq X] [DecidableEq U] in
private theorem norm_coreVector_le {p : Table X U Y Z} (hp : ∀ w s, 0 ≤ p w s)
    (a : X × U → I) {f : X × U → ℂ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ w, ‖f w‖ ≤ C)
    (u : U) (i : I) : ‖coreVector p a f u i‖ ≤ C := by
  rw [← sq_le_sq₀ (norm_nonneg _) hC,EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ x, C ^ 2 * conditional p u x := by
      refine sum_le_sum fun x _ => ?_
      change ‖f (x,u) * (Real.sqrt (conditional p u x) : ℂ) * (Redraw.flag i (a (x,u)) : ℂ)‖ ^ 2 ≤ _
      by_cases hx : a (x,u) = i
      · simp only [Redraw.flag,hx,ite_true,Complex.ofReal_one,mul_one,norm_mul,mul_pow,Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (conditional_nonneg hp u x)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf _) _) (conditional_nonneg hp _ _)
      · simpa [Redraw.flag,hx] using mul_nonneg (sq_nonneg C) (conditional_nonneg hp u x)
    _ ≤ C ^ 2 := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg C) (conditional_total p u)

omit [Fintype U] [DecidableEq U] in
theorem norm_coreCoefficient_le {p : Table X U Y Z} (hp : ∀ w s, 0 ≤ p w s)
    (a : X × U → I) {T : Matrix X X ℂ} (hT : ‖T‖ ≤ 1) {f h : X × U → ℂ} {C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hf : ∀ w, ‖f w‖ ≤ C) (hh : ∀ w, ‖h w‖ ≤ D) (u : U) (i j : I) :
    ‖coreCoefficient p a T f h u i j‖ ≤ C * D :=
  (norm_form_le hT _ _).trans (mul_le_mul (norm_coreVector_le hp a hC hf u i)
    (norm_coreVector_le hp a hD hh u j) (norm_nonneg _) hC)

variable [Fintype I]

def separated {K : Type} [Fintype K] (f : K → X × U → ℂ) (F : K → U → Y × Z → ℂ) : Signal X U Y Z :=
  fun w s => ∑ k, f k w * F k w.2 s

omit [DecidableEq X] in
private theorem sliceVector_separated {p : Table X U Y Z} (hp : ∀ w s, 0 ≤ p w s)
    (a : X × U → I) (r : ℝ) {K : Type} [Fintype K]
    (f : K → X × U → ℂ) (F : K → U → Y × Z → ℂ) (u : U) (s : Y × Z) :
    sliceVector (regularized p a r) (separated f F) u s =
      (Real.sqrt (ringColumn p u s) : ℂ) • ∑ k, ∑ i, (F k u s * (labelScale p a r u s i : ℂ)) •
        coreVector p a (f k) u i := by
  let R := Real.sqrt (ringColumn p u s)
  let m := conditional p u
  have hn : 0 ≤ ringColumn p u s := sum_nonneg fun x _ => hp (x,u) s
  have hs (x : X) : Real.sqrt (regularized p a r (x,u) s) = R * Real.sqrt (m x) * labelScale p a r u s (a (x,u)) := by
    rw [regularized_formula hp a r,Real.sqrt_mul (mul_nonneg hn (conditional_nonneg hp u x)),Real.sqrt_mul hn]
    rfl
  ext x
  let E := PiLp.proj 2 (𝕜 := ℂ) (fun _ : X => ℂ) x
  change (∑ k, f k (x,u) * F k u s) * (Real.sqrt (regularized p a r (x,u) s) : ℂ) =
    E ((R : ℂ) • ∑ k, ∑ i, (F k u s * (labelScale p a r u s i : ℂ)) • coreVector p a (f k) u i)
  simp only [map_smul,map_sum,smul_eq_mul]
  change _ = (R : ℂ) * ∑ k, ∑ i, F k u s * (labelScale p a r u s i : ℂ) *
    (f k (x,u) * (Real.sqrt (m x) : ℂ) * (Redraw.flag i (a (x,u)) : ℂ))
  rw [hs]
  push_cast
  simp only [mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single (a (x,u))]
  · simp only [Redraw.flag,ite_true,Complex.ofReal_one,mul_one]
    ring
  · intro i _ hi
    simp [Redraw.flag,Ne.symm hi]
  · simp

set_option maxHeartbeats 400000 in
theorem coefficient_factor {p : Table X U Y Z} (hp : ∀ w s, 0 ≤ p w s)
    (a : X × U → I) (r : ℝ) (T : Matrix X X ℂ)
    {K L : Type} [Fintype K] [Fintype L]
    (f : K → X × U → ℂ) (F : K → U → Y × Z → ℂ)
    (h : L → X × U → ℂ) (H : L → U → Y × Z → ℂ) (z : Z) :
    coefficient (massZ p) (regularized p a r) T (separated f F) (separated h H) z =
      ∑ y, ∑ u, ((ringColumn p u (y,z) / massZ p z : ℝ) : ℂ) *
        ∑ l, ∑ j, ∑ k, ∑ i, coreCoefficient p a T (f k) (h l) u i j *
          (star (F k u (y,z)) * H l u (y,z)) *
          ((labelScale p a r u (y,z) i * labelScale p a r u (y,z) j : ℝ) : ℂ) := by
  unfold coefficient jointCoefficient
  simp only [sum_div]
  refine sum_congr rfl fun y _ => sum_congr rfl fun u _ => ?_
  rw [sliceVector_separated hp a r f F,sliceVector_separated hp a r h H]
  simp only [form,map_smul,inner_smul_left,inner_smul_right,Complex.star_def,Complex.conj_ofReal,
    map_sum,sum_inner,inner_sum,Complex.ofReal_div,Complex.ofReal_mul,map_mul]
  have hR : (Real.sqrt (ringColumn p u (y,z)) : ℂ) * (Real.sqrt (ringColumn p u (y,z)) : ℂ) =
      (ringColumn p u (y,z) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (show 0 ≤ ringColumn p u (y,z) from
      sum_nonneg fun x _ => hp (x,u) (y,z))]
  simp only [mul_sum,sum_div,coreCoefficient,form]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [← hR]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner
end
