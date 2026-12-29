module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Reconstruction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Basis

/-! Fix the orientation of a charged word by conjugation on one active row.
The same row carries the two real coordinates and every exterior spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open QFTInfra.Foundation StatisticalMechanics.PhaseDiagram Stress.Fusion
open Collision.Ring (spinUnit)
open Length.Return (Active)

open Stress.Fusion.Cartesian (modes group charged mode_product product)
open Stress.Fusion.Charge (mode mode_eq)
open Stress.Fusion.Odd (coeff wave wave_expand wave_continuous read_sum spin_append)

namespace Word

variable {n m : ℕ} {ν : State}

theorem modes_integral (hν : Active ν) (t : Bool) (P N : List Site) :
    (∫ σ, modes t P σ * modes (!t) N σ ∂ν.toMeasure) = ((siteMoment ν P N).re : ℂ) := by
  rw [← hν.siteMoment_real]
  cases t
  · rw [hν.siteMoment_symm]
    apply integral_congr_ae
    filter_upwards with σ
    rw [mul_comm]
    simp [modes, mode]
    simp only [map_list_prod, List.map_map, Function.comp_def]
  · apply integral_congr_ae
    filter_upwards with σ
    simp [modes, mode]
    simp only [map_list_prod, List.map_map, Function.comp_def]

theorem product_integral (hν : Active ν) (t : Bool) (b : Fin n → Bool)
    (p : Site) (x : Fin n → Site) :
    (∫ σ, product t b p x σ ∂ν.toMeasure) =
      ((siteMoment ν (p :: group x b t) (group x b (!t))).re : ℂ) := by
  rw [← modes_integral hν t]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  rw [product, mode_product x b t, ← mul_assoc]
  rfl

theorem wave_integral (hν : Active ν) (t : Bool)
    (b : Fin n → Bool) (d : Fin m → Bool) (x : Fin n → Site) (y : Fin m → Site) :
    (∫ σ, wave b x σ * wave d y σ ∂ν.toMeasure) =
      (charged ν (group x b t ++ group y d t) (group x b (!t) ++ group y d (!t)) : ℂ) := by
  rw [charged,← modes_integral hν t]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only [wave]
  rw [mode_product x b t,mode_product y d t]
  simp only [modes,List.map_append,List.prod_append]
  ring

theorem head_lattice (hν : Active ν) (t : Bool) (w : ℂ)
    (k : Fin m → Fin 2) (p : Site) (y : Fin m → Site) :
    (∑ d, (w * coeff k d).re * charged ν (p :: group y d t) (group y d (!t))) =
      ∑ i : Fin 2, (w * Charge.weight t i).re *
        spinMoment (N := 2) ν (Fin.append k (fun _ : Fin 1 => i)) (Fin.append y (fun _ => p)) := by
  let G (i : Fin 2) (σ : SpinConfiguration 2) := ((σ p).val i : ℂ) *
    ((∏ j, (σ (y j)).val (k j) : ℝ) : ℂ)
  have hg (i) : Continuous (G i) :=
    (Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp
      (continuous_spin 2 p))).mul
      (Complex.continuous_ofReal.comp (continuous_spinProduct (N := 2) k y))
  have hi (i : Fin 2) : (∫ σ, G i σ ∂ν.toMeasure) = (spinMoment (N := 2) ν
      (Fin.append k (fun _ : Fin 1 => i)) (Fin.append y (fun _ => p)) : ℂ) := by
    rw [spinMoment,← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    dsimp only
    erw [spin_append k (fun _ => i) y (fun _ => p), Fin.prod_univ_one]
    exact (Complex.ofReal_mul _ _).symm.trans (congrArg Complex.ofReal (mul_comm _ _))
  rw [← read_sum ν (fun d => w * coeff k d) _ (fun d => Cartesian.continuous_product t d p y)
    (fun d => charged ν (p :: group y d t) (group y d (!t)))
    (fun d => product_integral hν t d p y),
    ← read_sum ν (fun i : Fin 2 => w * Charge.weight t i) G hg _ hi]
  apply congrArg Complex.re
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  have hl := wave_expand k y σ
  simp only [Cartesian.product,G,hl,wave,Finset.sum_mul,Finset.mul_sum,mode_eq t]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem pair_lattice (hν : Active ν)
    (l : Fin n → Fin 2) (k : Fin m → Fin 2) (x : Fin n → Site) (y : Fin m → Site)
    (t : (Fin n → Bool) → Bool) :
    spinMoment (N := 2) ν (Fin.append k l) (Fin.append y x) =
      ∑ b, ∑ d, (coeff l b * coeff k d).re *
        charged ν (group x b (t b) ++ group y d (t b))
          (group x b (!(t b)) ++ group y d (!(t b))) := by
  let I := (Fin n → Bool) × (Fin m → Bool)
  let F (i : I) (σ : SpinConfiguration 2) := wave i.1 x σ * wave i.2 y σ
  let w (i : I) := coeff l i.1 * coeff k i.2
  have hf (i : I) : Continuous (F i) := (wave_continuous _ _).mul (wave_continuous _ _)
  have h := read_sum ν w F hf _ (fun i => wave_integral hν (t i.1) i.1 i.2 x y)
  rw [Fintype.sum_prod_type] at h
  refine Eq.trans ?_ h
  rw [spinMoment,← Complex.ofReal_re (∫ σ, _ ∂ν.toMeasure),← integral_complex_ofReal]
  apply congrArg Complex.re
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  erw [spin_append k l y x, Complex.ofReal_mul, wave_expand, wave_expand]
  simp only [Fintype.sum_prod_type,I,F,w]
  rw [mul_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Word

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit
end
