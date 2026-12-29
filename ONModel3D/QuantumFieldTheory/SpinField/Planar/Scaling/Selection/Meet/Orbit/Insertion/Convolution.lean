module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.JetSum

/-! A product of independent contributions becomes a convolution
of their coefficients. Associativity is inherited from multiplication
of formal power series of multiplication operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest MeasureTheory Filter Finset
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries

variable {ι : Type*} [DecidableEq ι] {e : Estimates hk}

abbrev Row (ι : Type*) (hk : K.push q = q) := (ι →₀ ℕ) → regular hk

def convolve (x y : Row ι hk) (d : ι →₀ ℕ) :=
  ∑ a ∈ antidiagonal d, times (x a.1) (y a.2)

def matrix (x : Row ι hk) : MvPowerSeries ι (Module.End ℝ (regular hk)) :=
  fun d => multiply (x d)

theorem matrix_product (x y : Row ι hk) : matrix (convolve x y) = matrix x * matrix y := by
  apply MvPowerSeries.ext
  intro d
  rw [coeff_mul]
  apply LinearMap.ext
  intro f
  rw [LinearMap.sum_apply]
  change times (convolve x y d) f =
    ∑ a ∈ antidiagonal d, times (x a.1) (times (y a.2) f)
  rw [times_comm]
  have hs (v : regular hk) : times f v = multiply f v := rfl
  rw [hs,convolve,map_sum]
  exact sum_congr rfl fun a _ =>
    (times_comm f (times (x a.1) (y a.2))).trans (times_assoc ..)

omit [DecidableEq ι] in
theorem matrix_injective (e : Estimates hk) :
    Function.Injective (matrix (ι := ι) (hk := hk)) := by
  intro x y h
  funext d
  have he := congrArg (fun u : MvPowerSeries ι (Module.End ℝ (regular hk)) =>
    coeff d u ⟨_,regular_one e⟩) h
  change times (x d) ⟨_,regular_one e⟩ = times (y d) ⟨_,regular_one e⟩ at he
  have ht (z : regular hk) : times z ⟨_,regular_one e⟩ = z :=
    (times_comm ..).trans (LinearMap.congr_fun (multiply_one e) z)
  rwa [ht,ht] at he

theorem convolve_assoc (e : Estimates hk) (x y z : Row ι hk) :
    convolve (convolve x y) z = convolve x (convolve y z) := by
  apply matrix_injective e
  rw [matrix_product,matrix_product,matrix_product,matrix_product,mul_assoc]

def surface (w : Density ι e) (S : Finset Site) : Row ι hk := (w.image S).entry

def numerator (w : Density ι e) (S : Finset Site) (f : regular hk) : Row ι hk :=
  fun d => finite_step e S (times (w.entry d) f)

theorem equation (w : Density ι e) (S : Finset Site) (f : regular hk) :
    convolve (surface w S) (read w S f) = numerator w S f :=
  funext (weighted_read w S f)

theorem shifted_equation (x : Row ι hk) (w : Density ι e) (S : Finset Site) (f : regular hk) :
    convolve (convolve x (surface w S)) (read w S f) = convolve x (numerator w S f) := by
  rw [convolve_assoc e,equation]

theorem split_numerator (w y z : Density ι e) (S : Finset Site) (f : regular hk)
    (he : w.entry = convolve y.entry z.entry) (d : ι →₀ ℕ) :
    numerator w S f d = ∑ a ∈ antidiagonal d,
      finite_step e S (times (times (z.entry a.2) f) (y.entry a.1)) := by
  rw [numerator,he,convolve,times_comm]
  have h (u : regular hk) : times f u = multiply f u := rfl
  rw [h,map_sum,map_sum]
  refine sum_congr rfl fun a _ => congrArg (finite_step e S) ?_
  change times f (times _ _) = _
  rw [times_comm, times_assoc,times_comm (y.entry _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
