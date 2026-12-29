module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Law

/-! Coefficients are evaluated at fixed right labels, on the core
Hilbert space of the left row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner

open Finset Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator

variable {X U Y Z : Type} [Fintype X] [Fintype U] [Fintype Y] [Fintype Z] [DecidableEq X]

abbrev Signal (X U Y Z : Type) := X × U → Y × Z → ℂ

def sliceVector (p : Table X U Y Z) (g : Signal X U Y Z) (u : U) (s : Y × Z) : EuclideanSpace ℂ X :=
  WithLp.toLp 2 fun x => g (x,u) s * (Real.sqrt (p (x,u) s) : ℂ)

def form (T : Matrix X X ℂ) (ξ ζ : EuclideanSpace ℂ X) : ℂ :=
  inner ℂ ξ (toEuclideanCLM (𝕜 := ℂ) (n := X) T ζ)

def jointCoefficient (p : Table X U Y Z) (T : Matrix X X ℂ) (g h : Signal X U Y Z) (z : Z) : ℂ :=
  ∑ y, ∑ u, form T (sliceVector p g u (y,z)) (sliceVector p h u (y,z))

def coefficient (m : Z → ℝ) (p : Table X U Y Z) (T : Matrix X X ℂ) (g h : Signal X U Y Z) (z : Z) : ℂ :=
  jointCoefficient p T g h z / (m z : ℂ)

theorem norm_form_le {T : Matrix X X ℂ} (hT : ‖T‖ ≤ 1) (ξ ζ : EuclideanSpace ℂ X) :
    ‖form T ξ ζ‖ ≤ ‖ξ‖ * ‖ζ‖ := by
  let L := toEuclideanCLM (𝕜 := ℂ) (n := X) T
  refine (norm_inner_le_norm ξ (L ζ)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg ξ))
  refine (L.le_opNorm ζ).trans ?_
  rw [show ‖L‖ = ‖T‖ from l2_opNorm_toEuclideanCLM _]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hT (norm_nonneg ζ)

theorem norm_form_sub_le {T : Matrix X X ℂ} (hT : ‖T‖ ≤ 1) (ξ ζ ξ' ζ' : EuclideanSpace ℂ X) :
    ‖form T ξ ζ - form T ξ' ζ'‖ ≤ ‖ξ - ξ'‖ * ‖ζ‖ + ‖ξ'‖ * ‖ζ - ζ'‖ := by
  have he : form T ξ ζ - form T ξ' ζ' = form T (ξ - ξ') ζ + form T ξ' (ζ - ζ') := by
    simp only [form,inner_sub_left,inner_sub_right,map_sub]
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_form_le hT _ _) (norm_form_le hT _ _))

omit [Fintype U] [Fintype Y] [Fintype Z] [DecidableEq X] in
theorem sliceVector_norm_sq {p : Table X U Y Z} (hp : ∀ w s, 0 ≤ p w s)
    (g : Signal X U Y Z) (u : U) (s : Y × Z) :
    ‖sliceVector p g u s‖ ^ 2 = ∑ x, ‖g (x,u) s‖ ^ 2 * p (x,u) s := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun x _ => ?_
  change ‖g (x,u) s * (Real.sqrt (p (x,u) s) : ℂ)‖ ^ 2 = _
  simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hp _ _)]

omit [Fintype U] [Fintype Y] [Fintype Z] [DecidableEq X] in
theorem norm_sliceVector_le {p : Table X U Y Z} (hp : ∀ w s, 0 ≤ p w s)
    {g : Signal X U Y Z} (hg : ∀ w s, ‖g w s‖ ≤ 1) (u : U) (s : Y × Z) :
    ‖sliceVector p g u s‖ ≤ Real.sqrt (ringColumn p u s) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt (show 0 ≤ ringColumn p u s from sum_nonneg fun x _ => hp (x,u) s),
    sliceVector_norm_sq hp]
  exact sum_le_sum fun x _ => mul_le_of_le_one_left (hp _ _) (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hg _ _) 2)

omit [Fintype Z] in
theorem norm_coefficient_le_one {p : Table X U Y Z} (hp : ∀ w s, 0 ≤ p w s)
    {T : Matrix X X ℂ} (hT : ‖T‖ ≤ 1) {g h : Signal X U Y Z}
    (hg : ∀ w s, ‖g w s‖ ≤ 1) (hh : ∀ w s, ‖h w s‖ ≤ 1) (z : Z) :
    ‖coefficient (massZ p) p T g h z‖ ≤ 1 := by
  have hm : 0 ≤ massZ p z := sum_nonneg fun y _ => sum_nonneg fun w _ => hp w (y,z)
  by_cases h₀ : massZ p z = 0
  · simp [coefficient,h₀]
  have hj : ‖jointCoefficient p T g h z‖ ≤ massZ p z := by
    unfold jointCoefficient massZ
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
    rw [Fintype.sum_prod_type_right]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
    refine (norm_form_le hT _ _).trans ((mul_le_mul (norm_sliceVector_le hp hg u (y,z))
      (norm_sliceVector_le hp hh u (y,z)) (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    exact Real.mul_self_sqrt (sum_nonneg fun x _ => hp (x,u) (y,z))
  rw [coefficient,norm_div,Complex.norm_real,Real.norm_of_nonneg hm,div_le_iff₀ (lt_of_le_of_ne hm (Ne.symm h₀)),one_mul]
  exact hj

omit [Fintype Z] in
theorem coefficient_unit {p : Table X U Y Z} (hp : ∀ w s, 0 ≤ p w s)
    {T : Matrix X X ℂ} (hT : ‖T‖ ≤ 1) {g h : Signal X U Y Z}
    (hg : ∀ w s, ‖g w s‖ ≤ 1) (hh : ∀ w s, ‖h w s‖ ≤ 1) (z : Z) :
    |(coefficient (massZ p) p T g h z).re| ≤ 1 ∧ |(coefficient (massZ p) p T g h z).im| ≤ 1 :=
  ⟨(Complex.abs_re_le_norm _).trans (norm_coefficient_le_one hp hT hg hh z),
    (Complex.abs_im_le_norm _).trans (norm_coefficient_le_one hp hT hg hh z)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp.Inner
end
