module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Reflection.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Reflection.Finner
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Cone

/-!
# Moments of a reflected overlap
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection

open Critical NonGaussian MeasureTheory Filter
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

open NonGaussian.Pairing


variable {V : Type} [Fintype V] (u : Fin 2 → V → Site) (c : V → Fin 2)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {a : ℝ}

def overlap (a : ℝ) (σ : SpinConfiguration 2) :=
  a * ∑ v, (σ (u 0 v)).val (c v) * (σ (u 1 v)).val (c v)

theorem continuous_overlap (a : ℝ) : Continuous (overlap u c a) :=
  continuous_const.mul (continuous_finsetSum _ fun v _ =>
    (Fold.continuous_leg (c v) (u 0 v)).mul (Fold.continuous_leg (c v) (u 1 v)))

def wick (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : ℝ)
    (b d : Fin 2) (v w : V) :=
  a * (if c v = c w then twoPoint ν (u d w - u b v) / 2 else 0)

def slots (n : ℕ) : Fin (n*2) ≃ Fin n × Fin 2 := finProdFinEquiv.symm

theorem powers (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : ℝ) (n : ℕ) :
    (∫ σ, overlap u c a σ ^ n ∂ν.toMeasure) =
      ∑ w : Fin n → V, a^n * spinMoment ν
        (fun i => c (w (arg (slots n) i)))
        (fun i => u ((slots n) i).2 (w (arg (slots n) i))) := by
  let l (w : Fin n → V) (i : Fin (n*2)) := c (w (arg (slots n) i))
  let z (w : Fin n → V) (i : Fin (n*2)) := u ((slots n) i).2 (w (arg (slots n) i))
  let F (w : Fin n → V) (σ : SpinConfiguration 2) := ∏ i, (σ (z w i)).val (l w i)
  have hf (w) : Continuous (F w) := continuous_spinProduct (N := 2) (l w) (z w)
  have he (σ : SpinConfiguration 2) :
      overlap u c a σ ^ n = a^n * ∑ w, F w σ := by
    rw [overlap, mul_pow, Fintype.sum_pow]
    refine congrArg (a^n * ·) (Finset.sum_congr rfl fun w _ => ?_)
    let L (p : Fin n × Fin 2) := (σ (u p.2 (w p.1))).val (c (w p.1))
    refine Eq.trans ?_ (Equiv.prod_comp (slots n) L).symm
    simp only [Fintype.prod_prod_type, Fin.prod_univ_two, L]
  simp_rw [he]
  have hi (w) := (hf w).integrable_of_hasCompactSupport (μ := ν.toMeasure) (.of_compactSpace _)
  rw [integral_const_mul, integral_finsetSum _ (fun w _ => hi w), Finset.mul_sum]
  rfl

theorem power_le (hν : IsFreeBoundaryState betaChi ν) (ha : 0 ≤ a) (n : ℕ) :
    (∫ σ, overlap u c a σ ^ n ∂ν.toMeasure) ≤
      ∑ w : Fin n → V, pairSum (fun i j =>
        wick u c ν a ((slots n) i).2 ((slots n) j).2 (w (arg (slots n) i))
          (w (arg (slots n) j))) Finset.univ := by
  rw [powers]
  refine Finset.sum_le_sum fun w _ => ?_
  let l (i : Fin (n*2)) := c (w (arg (slots n) i))
  let z (i : Fin (n*2)) := u ((slots n) i).2 (w (arg (slots n) i))
  have h := (spinMoment_bound hν l z).2
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg ha n)).trans_eq
    (scaled (sameColor l (fun i j => twoPoint ν (z j-z i)/2)) a
      (s := Finset.univ) (n := n) (by simp)).symm

theorem moment [Nonempty V] (hν : IsFreeBoundaryState betaChi ν) (ha : 0 ≤ a)
    {A : ℝ} (hA : 0 ≤ A)
    (hpos : ∀ b d v w, 0 ≤ wick u c ν a b d v w)
    (ht : ∀ b d, b ≠ d → (∑ v, wick u c ν a b d v v) ≤ A)
    (hh : ∀ b d, (∑ v, ∑ w, wick u c ν a b d v w ^ 2) ≤ (1/8 : ℝ)^2)
    {N : ℕ} (hN : A ≤ (N:ℝ)/4) (n : ℕ) :
    (∫ σ, overlap u c a σ ^ n ∂ν.toMeasure) ≤
      (2:ℝ)^N * (n.factorial * (1/2 : ℝ)^n) := by
  classical
  let e := slots n
  refine (power_le u c hν ha n).trans ?_
  have ht' (i j : Fin (n*2)) (hne : i ≠ j) (hij : arg e i = arg e j) :
      (∑ v, wick u c ν a (e i).2 (e j).2 v v) ≤ A :=
    ht _ _ fun he => hne (e.injective (Prod.ext hij he))
  refine (placements e (fun i j => wick u c ν a (e i).2 (e j).2)
    (fun _ _ => hpos _ _) ht' (fun _ _ => hh _ _) (by norm_num)).trans ?_
  exact trace_series e hA hN (by simp)

theorem overlap_le [Nonempty V] (hν : IsFreeBoundaryState betaChi ν) (ha : 0 ≤ a)
    {A : ℝ} (hA : 0 ≤ A)
    (hpos : ∀ b d v w, 0 ≤ wick u c ν a b d v w)
    (ht : ∀ b d, b ≠ d → (∑ v, wick u c ν a b d v v) ≤ A)
    (hh : ∀ b d, (∑ v, ∑ w, wick u c ν a b d v w ^ 2) ≤ (1/8 : ℝ)^2)
    {N : ℕ} (hN : A ≤ (N:ℝ)/4) :
    (∫ σ, Real.exp (overlap u c a σ) ∂ν.toMeasure) ≤ (2:ℝ)^N * 2 :=
  exponential (continuous_overlap u c a) N (moment u c hν ha hA hpos ht hh hN)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price.Reflection
end
