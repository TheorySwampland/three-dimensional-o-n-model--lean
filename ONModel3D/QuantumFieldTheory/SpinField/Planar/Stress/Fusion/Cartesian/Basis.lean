module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian.Group

/-!
# Cartesian components and charged pairs

The pair contraction is the average of its two charge orientations.
All exterior components are expanded independently with their original
real or imaginary coefficient.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian

open Critical Critical.Interaction Scaling.Collision NonGaussian Filter
open QFTInfra.Foundation MeasureTheory StatisticalMechanics.PhaseDiagram
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Ring (spinUnit)
open NonGaussian.Harmonic.Spatial (point index)
open Fusion.Charge (mode mode_eq continuous_mode reading Channel representative_limit)
open scoped Topology ComplexConjugate


variable {n : ℕ}

/-- Coefficient for the positive or negative charge in a Cartesian spin. -/
def coord (i : Fin 2) (t : Bool) : ℂ :=
  if i = 0 then 1 / 2 else if t then -Complex.I / 2 else Complex.I / 2

theorem coord_sum (i : Fin 2) (s : Spin 2) :
    (s.val i : ℂ) = ∑ t, coord i t * mode t s := by
  fin_cases i <;> rw [Fintype.sum_bool, mode_eq, mode_eq] <;>
    apply Complex.ext <;>
    norm_num [coord, Charge.weight, Fin.sum_univ_two, div_eq_mul_inv] <;> ring_nf <;> rfl

def pairing (s t : Spin 2) : ℝ := ∑ i : Fin 2, s.val i * t.val i

theorem pairing_eq (b : Bool) (s t : Spin 2) :
    (pairing s t : ℂ) = (mode b s * mode (!b) t + mode b t * mode (!b) s) / 2 := by
  cases b <;> simp only [mode_eq] <;> apply Complex.ext <;>
    norm_num [pairing, Charge.weight, Fin.sum_univ_two, div_eq_mul_inv] <;> ring

def weight (i : Fin 2) (l : Fin n → Fin 2) (t : Bool) (b : Fin n → Bool) : ℂ :=
  coord i t * ∏ j, coord (l j) (b j)

def spinProduct (i : Fin 2) (l : Fin n → Fin 2) (p : Site) (x : Fin n → Site)
    (σ : SpinConfiguration 2) : ℝ :=
  (σ p).val i * ∏ j, (σ (x j)).val (l j)

def product (t : Bool) (b : Fin n → Bool) (p : Site) (x : Fin n → Site)
    (σ : SpinConfiguration 2) : ℂ :=
  mode t (σ p) * ∏ j, mode (b j) (σ (x j))

theorem spinProduct_expand (i : Fin 2) (l : Fin n → Fin 2) (p : Site) (x : Fin n → Site)
    (σ : SpinConfiguration 2) :
    (spinProduct i l p x σ : ℂ) =
      ∑ t, ∑ b, weight i l t b * product t b p x σ := by
  rw [spinProduct, Complex.ofReal_mul, Complex.ofReal_prod]
  have he (j : Fin n) : ((σ (x j)).val (l j) : ℂ) = ∑ t, coord (l j) t * mode t (σ (x j)) :=
    coord_sum (l j) _
  rw [coord_sum i]
  simp only [he, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => ?_
  unfold weight product
  ring

theorem continuous_product (t : Bool) (b : Fin n → Bool) (p : Site) (x : Fin n → Site) :
    Continuous (product t b p x) :=
  ((continuous_mode t).comp (continuous_apply p)).mul
    (continuous_finsetProd _ fun j _ => (continuous_mode (b j)).comp (continuous_apply (x j)))

theorem continuous_pairing (u v : Site) :
    Continuous (fun σ : SpinConfiguration 2 => pairing (σ u) (σ v)) := by
  unfold pairing
  exact continuous_finsetSum _ fun i _ =>
    ((EuclideanSpace.proj i).continuous.comp (continuous_spin 2 u)).mul
      ((EuclideanSpace.proj i).continuous.comp (continuous_spin 2 v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian
end
