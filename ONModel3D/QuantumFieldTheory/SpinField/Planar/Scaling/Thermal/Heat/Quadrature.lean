module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Merge
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact signed quadrature for two copies of a magnetic table.
Each atom is a tensor product of real integrable leg functions. The
same atom masses occur in the linear and quadratic coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature

open Finset MeasureTheory Set
open QFTInfra.Foundation (Point)
open Diagonal (Positions)

variable {m n : ℕ} {K : Fin m → Set (Point 2)}

abbrev Position (m : ℕ) := Fin m → Point 2

def domain (K : Fin m → Set (Point 2)) : Measure (Position m) :=
  Measure.pi (fun i => volume.restrict (K i))

def double (K : Fin m → Set (Point 2)) (i : Fin m) := K i ×ˢ K i

def mass (K : Fin m → Set (Point 2)) (w : Fin m → Point 2 → ℝ) : ℝ :=
  ∏ i, ∫ x in K i, w i x

def product (w : Fin m → Point 2 → ℝ) (x : Position m) : ℝ := ∏ i, w i (x i)

def first (z : Positions (Fin m)) : Position m := fun i => (z i).1

def second (z : Positions (Fin m)) : Position m := fun i => (z i).2

variable {w v : Fin m → Point 2 → ℝ}

theorem single (hw : ∀ i, IntegrableOn (w i) (K i)) :
    Integrable (product w) (domain K) ∧
      (∫ x, product w x ∂domain K) = mass K w :=
  ⟨Integrable.fintype_prod (f := w) (μ := fun i => volume.restrict (K i)) hw,
    integral_fintype_prod_eq_prod (μ := fun i => volume.restrict (K i)) w⟩

theorem paired (hw : ∀ i, IntegrableOn (w i) (K i)) (hv : ∀ i, IntegrableOn (v i) (K i)) :
    Integrable (fun z => product w (first z) * product v (second z))
      (Diagonal.domain (double K)) ∧
      (∫ z, product w (first z) * product v (second z) ∂Diagonal.domain (double K)) =
        mass K w * mass K v := by
  let F (i : Fin m) (z : Point 2 × Point 2) := w i z.1 * v i z.2
  have he (z : Positions (Fin m)) : product w (first z) * product v (second z) =
      ∏ i, F i (z i) := by
    simp only [product,first,second,F,prod_mul_distrib]
  simp_rw [he]
  constructor
  · refine Integrable.fintype_prod (f := F) (μ := fun i => volume.restrict (double K i)) ?_
    intro i
    rw [double,Measure.volume_eq_prod,← Measure.prod_restrict]
    exact Integrable.mul_prod (hw i) (hv i)
  · rw [Diagonal.domain,integral_fintype_prod_eq_prod F,mass,mass,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [double,Measure.volume_eq_prod]
    exact setIntegral_prod_mul (w i) (v i) (K i) (K i)

variable {a : Fin n → Fin m → Point 2 → ℝ}

/-- The linear signed perturbation has exactly the atom masses as its coefficients. -/
theorem linear (ha : ∀ j i, IntegrableOn (a j i) (K i)) (F : Fin n → ℝ) :
    Integrable (fun x => ∑ j, product (a j) x * F j) (domain K) ∧
    (∫ x, ∑ j, product (a j) x * F j ∂domain K) = ∑ j, mass K (a j) * F j := by
  have hi (j : Fin n) := (single (ha j)).1.mul_const (F j)
  refine ⟨integrable_finsetSum _ fun j _ => hi j,?_⟩
  rw [integral_finsetSum _ fun j _ => hi j]
  exact sum_congr rfl fun j _ => by rw [integral_mul_const,(single (ha j)).2]

/-- The two replicas are integrated on the paired domain used for
the diagonal estimate, keeping the weights signed. -/
theorem square (ha : ∀ j i, IntegrableOn (a j i) (K i)) (F : Fin n → Fin n → ℝ) :
    Integrable (fun z => ∑ j, ∑ k, (product (a j) (first z) * product (a k) (second z)) * F j k)
      (Diagonal.domain (double K)) ∧
    (∫ z, ∑ j, ∑ k, (product (a j) (first z) * product (a k) (second z)) * F j k
        ∂Diagonal.domain (double K)) =
      ∑ j, mass K (a j) * ∑ k, mass K (a k) * F j k := by
  have hi (j k : Fin n) := (paired (ha j) (ha k)).1.mul_const (F j k)
  have hj (j : Fin n) := integrable_finsetSum Finset.univ fun k _ => hi j k
  refine ⟨integrable_finsetSum _ fun j _ => hj j,?_⟩
  rw [integral_finsetSum _ fun j _ => hj j]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hi j k,mul_sum]
  exact sum_congr rfl fun k _ => by rw [integral_mul_const,(paired (ha j) (ha k)).2,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature
