module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart.Direction

/-! Coefficient extraction on a single real ray gives the homogeneous
functional used by the finite-word chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis


open Filter Finset Module Reference Reference.Action Reference.Action.Series MvPowerSeries
open scoped Classical Topology

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {a : ι → MvPowerSeries κ ℝ}


open UniqueCFT.Rigidity.Approx (level mem_level)
open Reference.Substitution (mon)

def line (y : ι → ℝ) (i : ι) : MvPowerSeries Unit ℝ := C (y i) * X ()

omit [Fintype ι] [DecidableEq ι] in
theorem line_zero (y : ι → ℝ) (i : ι) : constantCoeff (line y i) = 0 := by
  simp [line]

omit [DecidableEq ι] in
theorem monomial_line (y : ι → ℝ) (d : ι →₀ ℕ) :
    d.prod (fun i n => line y i ^ n) = C (mon d y) * X () ^ d.degree := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [line,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,mon,
    map_prod,map_pow,Finsupp.degree_eq_sum]

omit [DecidableEq ι] in
theorem direction (p : MvPowerSeries ι ℝ) (n : ℕ) (y : ι → ℝ) :
    coeff (Finsupp.single () n) (subst (line y) p) = Chart.direction p n y := by
  rw [reduced_coeff (line_zero y),Finsupp.degree_single,Chart.direction]
  simp only [monomial_line,coeff_C_mul,coeff_X_pow]
  have he (d : ι →₀ ℕ) : Finsupp.single () n = Finsupp.single () d.degree ↔ d.degree = n :=
    ⟨fun h => (by simpa using (congrArg Finsupp.degree h).symm),fun h => by rw [h]⟩
  simp only [he,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,← sum_filter]
  congr 1
  ext d
  simp [mem_terms,mem_level]
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem line_coeff (y : ι → ℝ) (i : ι) (n : ℕ) :
    coeff (Finsupp.single () (n+1)) (line y i) = if n = 0 then y i else 0 := by
  rw [line,coeff_C_mul,← pow_one (X () : MvPowerSeries Unit ℝ),coeff_X_pow]
  have he : Finsupp.single () (n+1) = Finsupp.single () 1 ↔ n = 0 :=
    ⟨fun h => by simpa using congrArg Finsupp.degree h,fun h => by rw [h]⟩
  simp only [he,mul_ite,mul_one,mul_zero]

omit [DecidableEq ι] [DecidableEq κ] in
theorem subst_base (ha : ∀ i, constantCoeff (a i) = 0) (p : MvPowerSeries ι ℝ) :
    constantCoeff (subst a p) = constantCoeff p := by
  rw [← coeff_zero_eq_constantCoeff_apply,reduced_coeff ha,map_zero]
  have he : terms ι 0 = {0} := by ext d; simp [mem_terms,Finsupp.degree_eq_zero_iff]
  simp [he]

theorem ray_ext {p q : MvPowerSeries Unit ℝ} (h : constantCoeff p = constantCoeff q)
    (hh : ∀ n : ℕ, coeff (Finsupp.single () (n+1)) p = coeff (Finsupp.single () (n+1)) q) :
    p = q := by
  apply MvPowerSeries.ext
  intro d
  have he : d = Finsupp.single () (d ()) := by apply Finsupp.ext; intro i; cases i; simp
  rw [he]
  cases d () with
  | zero => simpa only [Finsupp.single_zero,coeff_zero_eq_constantCoeff_apply]
  | succ n => exact hh n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis
end
