module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Phase

/-!
# Charged readings as finite linear combinations of magnetic components

A positive or negative charge specifies the sign of the imaginary
component. The two lists retain separate slot indices even when a site
appears more than once.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Charge

open Critical Critical.Interaction Scaling.Collision NonGaussian Filter
open QFTInfra.Foundation MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian.Harmonic.Spatial (point)
open Scaling.Collision.Ring (spinUnit)
open scoped Topology ComplexConjugate


def mode (b : Bool) (s : Spin 2) : ℂ :=
  if b then (XY.point s : ℂ) else conj (XY.point s : ℂ)

def weight (b : Bool) (k : Fin 2) : ℂ :=
  if k = 0 then 1 else if b then Complex.I else -Complex.I

theorem mode_eq (b : Bool) (s : Spin 2) :
    mode b s = ∑ k : Fin 2, weight b k * (s.val k : ℂ) := by
  have hr : (XY.point s : ℂ).re = s.val 0 := Residence.re_point s
  have hi : (XY.point s : ℂ).im = s.val 1 := Harmonic.Magnetic.im_point s
  cases b <;> apply Complex.ext <;> simp [mode, weight, Fin.sum_univ_two, hr, hi] <;> rfl

theorem continuous_mode (b : Bool) : Continuous (mode b) := by
  have h : Continuous fun s : Spin 2 => (XY.point s : ℂ) :=
    continuous_subtypeVal.comp XY.point.continuous
  cases b
  · exact h.star
  · exact h

variable {I : Type} {n : ℕ}

def signs (p q : ℕ) : Fin (p + q) → Bool :=
  Fin.append (fun _ : Fin p => true) (fun _ : Fin q => false)

def coefficient (b : Fin n → Bool) (l : Fin n → Fin 2) : ℝ :=
  (∏ j, weight (b j) (l j)).re

theorem prod_get (p : List I) (f : I → ℂ) :
    (∏ j, f (p.get j)) = (p.map f).prod := by
  rw [← List.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

theorem list_word (P N : List I) (x : I → Site) (σ : SpinConfiguration 2) :
    (∏ j, mode (signs P.length N.length j) (σ (x (Fin.append P.get N.get j)))) =
      ((P.map x).map (fun i => (XY.point (σ i) : ℂ))).prod *
        conj ((N.map x).map (fun i => (XY.point (σ i) : ℂ))).prod := by
  rw [Fin.prod_univ_add]
  simp only [signs, Fin.append_left, Fin.append_right, mode, ite_true, Bool.false_eq_true,
    ite_false, ← map_prod, List.map_map, Function.comp_def]
  rw [prod_get P (fun i => (XY.point (σ (x i)) : ℂ)),
    prod_get N (fun i => (XY.point (σ (x i)) : ℂ))]

theorem mode_spinMoment (ν : State) (x : Fin n → Site) (b : Fin n → Bool) :
    (∫ σ, ∏ j, mode (b j) (σ (x j)) ∂ν.toMeasure).re =
      ∑ l : Fin n → Fin 2, coefficient b l * spinMoment ν l x := by
  let W (l : Fin n → Fin 2) := ∏ j, weight (b j) (l j)
  let G (l : Fin n → Fin 2) (σ : SpinConfiguration 2) := ∏ j, (σ (x j)).val (l j)
  have he (σ : SpinConfiguration 2) :
      (∏ j, mode (b j) (σ (x j))) = ∑ l, W l * (G l σ : ℂ) := by
    simp only [mode_eq, Fintype.prod_sum, Finset.prod_mul_distrib, W, G, Complex.ofReal_prod]
  have hint (l : Fin n → Fin 2) : Integrable (fun σ => W l * (G l σ : ℂ)) ν.toMeasure := by
    have hc : Continuous (G l) := continuous_spinProduct (N := 2) l x
    exact ((Complex.continuous_ofReal.comp hc).const_mul (W l)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp_rw [he]
  rw [integral_finsetSum _ (fun l _ => hint l), Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, integral_complex_ofReal, Complex.mul_re, Complex.ofReal_im,
    Complex.ofReal_re, mul_zero, sub_zero]
  rfl

/-- Lattice point readout, including its magnetic unit. -/
theorem site_expansion (ν : State) (z : UnitFn) (k : ℕ) (P N : List I) (x : I → Site) :
    Cloud.site ν z k (P.map x) (N.map x) =
      ∑ l, coefficient (signs P.length N.length) l *
        (spinUnit z k ^ (P.length + N.length) *
          spinMoment ν l (x ∘ Fin.append P.get N.get)) := by
  have he := mode_spinMoment ν (x ∘ Fin.append P.get N.get) (signs P.length N.length)
  simp only [Function.comp_apply, list_word] at he
  rw [Cloud.site, List.length_map, List.length_map, siteMoment, he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Charge
end
