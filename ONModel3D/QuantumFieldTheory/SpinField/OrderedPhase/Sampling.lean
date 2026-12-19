module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Definition
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-! Lattice sampling at an arbitrary positive real scale. A single summable
weight controls all configurations on each bounded set of vector tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace

variable {N : ℕ+}

/-- Sampling point in the physical coordinates of the question. -/
def samplePoint (R : Scale) (x : Site) : Point 2 := fun i => (x i : ℝ) / R.val

theorem samplePoint_injective (R : Scale) : Function.Injective (samplePoint R) := by
  intro x y he
  funext i
  exact Int.cast_injective (α := ℝ) ((div_left_inj₀ R.property.ne').mp (congrFun he i))

theorem samplePoint_zero (R : Scale) : samplePoint R 0 = 0 := by
  ext i
  simp [samplePoint]

/-- The inverse fourth power is summable on the scaled three-dimensional lattice. -/
theorem summable_samplePoint (R : Scale) :
    Summable fun x => ‖samplePoint R x‖⁻¹ ^ 4 := by
  have hR := R.property.ne'
  let b := (Pi.basisFun ℝ (Fin 3)).isUnitSMul (w := fun _ => R.val⁻¹)
    (fun _ => (inv_ne_zero hR).isUnit)
  let L := Submodule.span ℤ (Set.range b)
  let e (x : Site) : L := ⟨samplePoint R x, by
    apply (b.mem_span_iff_repr_mem ℤ _).mpr
    intro i
    use x i
    dsimp [b]
    rw [Module.Basis.repr_isUnitSMul]
    simp [samplePoint, Units.smul_def, div_eq_mul_inv]
    rw [mul_left_comm, mul_inv_cancel₀ hR, mul_one]⟩
  have he : Function.Injective e := fun _ _ he =>
    samplePoint_injective R (congrArg (fun z : L => z.val) he)
  have hdim : Module.finrank ℤ L = 3 := by
    rw [ZLattice.rank ℝ L, Module.finrank_fintype_fun_eq_card]
    simp
  have hc (x : Site) : ‖e x‖ = ‖samplePoint R x‖ := (Submodule.norm_coe (e x)).symm
  simpa only [Function.comp_def, hc] using
    (ZLattice.summable_norm_pow_inv L 4 (by omega)).comp_injective he

/-- Retain the value at the origin separately from the decaying tail. -/
def sampleWeight (R : Scale) : Site → ℝ :=
  Function.update (fun x => ‖samplePoint R x‖⁻¹ ^ 4) 0 1

theorem sampleWeight_nonneg (R : Scale) (x : Site) : 0 ≤ sampleWeight R x := by
  by_cases hx : x = 0
  · simp [sampleWeight, hx]
  · rw [sampleWeight, Function.update_of_ne hx]
    positivity

theorem summable_sampleWeight (R : Scale) : Summable (sampleWeight R) :=
  (summable_samplePoint R).update 0 1

def sampleSeminorm (N : ℕ+) : Seminorm ℝ (SpinTest N) :=
  SchwartzMap.seminorm ℝ 0 0 + SchwartzMap.seminorm ℝ 4 0

theorem continuous_sampleSeminorm (N : ℕ+) : Continuous (sampleSeminorm N) := by
  have h := (schwartz_withSeminorms ℝ (Point 2) (SpinSpace N)).continuous_seminorm
  exact (h (0,0)).add (h (4,0))

theorem norm_sample_le (R : Scale) (x : Site) (f : SpinTest N) :
    ‖f (samplePoint R x)‖ ≤ sampleWeight R x * sampleSeminorm N f := by
  rw [sampleSeminorm, add_apply]
  by_cases hx : x = 0
  · subst x
    rw [sampleWeight, Function.update_self, one_mul]
    exact (SchwartzMap.norm_le_seminorm ℝ f _).trans (le_add_of_nonneg_right (apply_nonneg _ f))
  · have hn : 0 < ‖samplePoint R x‖ :=
      norm_pos_iff.mpr fun he => hx (samplePoint_injective R (he.trans (samplePoint_zero R).symm))
    rw [sampleWeight, Function.update_of_ne hx, inv_pow, le_inv_mul_iff₀ (pow_pos hn _)]
    exact (SchwartzMap.norm_pow_mul_le_seminorm ℝ f 4 _).trans
      (le_add_of_nonneg_left (apply_nonneg _ f))

theorem summable_norm_sample (R : Scale) (f : SpinTest N) :
    Summable fun x => ‖f (samplePoint R x)‖ :=
  ((summable_sampleWeight R).mul_right (sampleSeminorm N f)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun x => norm_sample_le R x f)

/-- Evaluation as a continuous map from vector Schwartz space to spin space. -/
def evaluate (N : ℕ+) (y : Point 2) : SpinTest N →L[ℝ] SpinSpace N :=
  (BoundedContinuousFunction.evalCLM ℝ y).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℝ _ _)

/-- A single centered spin as an element of the strong dual. -/
def atom (v : SpinSpace N) (R : Scale) (σ : SpinConfiguration N) (x : Site) : Field N :=
  R.val ^ (-(5 : ℝ) / 2) • (innerSL ℝ ((σ x).val - v)).comp (evaluate N (samplePoint R x))

theorem atom_apply (v : SpinSpace N) (R : Scale) (σ : SpinConfiguration N) (x : Site)
    (f : SpinTest N) :
    atom v R σ x f = R.val ^ (-(5 : ℝ) / 2) * ⟪f (samplePoint R x), (σ x).val - v⟫_ℝ := by
  rw [real_inner_comm]
  rfl

theorem continuous_atom (v : SpinSpace N) (R : Scale) (x : Site) :
    Continuous fun σ => atom v R σ x := by
  let L : StrongDual ℝ (SpinSpace N) →L[ℝ] Field N :=
    (evaluate N (samplePoint R x)).precomp ℝ
  have hc : Continuous fun σ : SpinConfiguration N => (σ x).val - v :=
    (continuous_subtypeVal.comp (continuous_apply x)).sub continuous_const
  exact continuous_const_smul (R.val ^ (-(5 : ℝ) / 2)) |>.comp
    (L.continuous.comp ((innerSL ℝ).continuous.comp hc))

def atomWeight (v : SpinSpace N) (R : Scale) (x : Site) : ℝ :=
  (R.val ^ (-(5 : ℝ) / 2) * (1 + ‖v‖)) * sampleWeight R x

theorem summable_atomWeight (v : SpinSpace N) (R : Scale) : Summable (atomWeight v R) :=
  (summable_sampleWeight R).mul_left _

theorem atomWeight_nonneg (v : SpinSpace N) (R : Scale) (x : Site) : 0 ≤ atomWeight v R x :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg R.property.le _) (by positivity))
    (sampleWeight_nonneg R x)

theorem norm_atom_le (v : SpinSpace N) (R : Scale) (σ : SpinConfiguration N)
    (x : Site) (f : SpinTest N) :
    ‖atom v R σ x f‖ ≤ atomWeight v R x * sampleSeminorm N f := by
  have hR := Real.rpow_nonneg R.property.le (-(5 : ℝ) / 2)
  have hs : ‖(σ x).val - v‖ ≤ 1 + ‖v‖ := by
    simpa using norm_sub_le (σ x).val v
  rw [atom_apply, norm_mul, Real.norm_of_nonneg hR]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hR).trans ?_
  rw [mul_comm ‖f _‖, atomWeight, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hs (norm_sample_le R x f) (norm_nonneg _) (by positivity)) hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
