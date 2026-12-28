module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cartesian.Limit

/-!
# Cartesian charge expansion of a two-word reading

The orientation is chosen separately for each assignment of the
inner word. The exterior word uses that same orientation. A single
remaining charge can then be converted back to two real coordinates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Critical Critical.Interaction Scaling.Collision NonGaussian Filter
open QFTInfra.Foundation MeasureTheory StatisticalMechanics.PhaseDiagram
open Scaling.Collision.Ring (spinUnit)
open NonGaussian.Harmonic.Spatial (point index)
open Fusion.Charge (mode mode_eq continuous_mode reading Channel representative_limit)
open Fusion.Cartesian (coord coord_sum modes group length_group group_map group_perm
  modes_integral mode_product charged spin_limit)
open scoped Topology ComplexConjugate

variable {n m : ℕ} {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ}

def coeff (l : Fin n → Fin 2) (b : Fin n → Bool) : ℂ :=
  ∏ i, coord (l i) (b i)

def wave (b : Fin n → Bool) (x : Fin n → Site) (σ : SpinConfiguration 2) : ℂ :=
  ∏ i, mode (b i) (σ (x i))

theorem wave_continuous (b : Fin n → Bool) (x : Fin n → Site) : Continuous (wave b x) :=
  continuous_finsetProd _ fun i _ => (continuous_mode (b i)).comp (continuous_apply (x i))

theorem wave_expand (l : Fin n → Fin 2) (x : Fin n → Site) (σ : SpinConfiguration 2) :
    ((∏ i, (σ (x i)).val (l i) : ℝ) : ℂ) = ∑ b, coeff l b * wave b x σ := by
  have he (i) := coord_sum (l i) (σ (x i))
  simp only [Complex.ofReal_prod,he,Fintype.prod_sum,Finset.prod_mul_distrib,coeff,wave]

private theorem read_sum {I : Type} [Fintype I] (ν : State) (w : I → ℂ)
    (F : I → SpinConfiguration 2 → ℂ) (hF : ∀ i, Continuous (F i))
    (P : I → ℝ) (h : ∀ i, (∫ σ, F i σ ∂ν.toMeasure) = (P i : ℂ)) :
    (∫ σ, ∑ i, w i * F i σ ∂ν.toMeasure).re = ∑ i, (w i).re * P i := by
  have hi (i : I) : Integrable (fun σ => w i * F i σ) ν.toMeasure :=
    ((hF i).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum _ (fun i _ => hi i),Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,h]; simp

theorem wave_integral (hν : IsFreeBoundaryState betaChi ν) (t : Bool)
    (b : Fin n → Bool) (d : Fin m → Bool) (x : Fin n → Site) (y : Fin m → Site) :
    (∫ σ, wave b x σ * wave d y σ ∂ν.toMeasure) =
      (charged ν (group x b t ++ group y d t) (group x b (!t) ++ group y d (!t)) : ℂ) := by
  rw [charged,← modes_integral hν t]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only [wave]
  rw [mode_product x b t,mode_product y d t]
  simp only [modes,List.map_append,List.prod_append]
  ring

private theorem spin_append (k : Fin m → Fin 2) (l : Fin n → Fin 2)
    (y : Fin m → Site) (x : Fin n → Site) (σ : SpinConfiguration 2) :
    (∏ i, (σ (Fin.append y x i)).val (Fin.append k l i)) =
      (∏ i, (σ (y i)).val (k i)) * ∏ i, (σ (x i)).val (l i) := by
  rw [Fin.prod_univ_add]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) (Finset.prod_congr rfl fun i _ => ?_)
  · erw [Fin.append_left y x, Fin.append_left k l]
  erw [Fin.append_right y x, Fin.append_right k l]

theorem head_lattice (hν : IsFreeBoundaryState betaChi ν) (t : Bool) (w : ℂ)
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
    (fun d => Cartesian.product_integral hν t d p y),
    ← read_sum ν (fun i : Fin 2 => w * Charge.weight t i) G hg _ hi]
  apply congrArg Complex.re
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  have hl := wave_expand k y σ
  simp only [Cartesian.product,G,hl,wave,Finset.sum_mul,Finset.mul_sum,mode_eq t]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem pair_lattice (hν : IsFreeBoundaryState betaChi ν)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
