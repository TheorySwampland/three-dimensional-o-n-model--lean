module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Smear
import Mathlib.Tactic.Linarith

/-! # The centered ray primitive is a local mirror representative

The two discrete increments at each point of the ray fit into the
original support enlarged by twice the number of steps. The equilibrium
mean vanishes before the primitive is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : Normal} {q : ℤ}

open Stress.Fixed
open Difference (middle step endPoint)
open StatisticalMechanics (shift continuous_shift)

theorem center_site (hν : IsFreeBoundaryState betaChi ν) (T : Sensor)
    (x : Site) (i j : Fin 3) :
    (∫ σ, T.localValue ν x σ i j ∂ν.toMeasure) = 0 := by
  have hi : Continuous (fun σ => T.value i j (shift x σ)) :=
    (T.value i j).continuous.comp (continuous_shift x)
  unfold Sensor.localValue
  rw [integral_sub (hi.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_const _),integral_const,probReal_univ,one_smul]
  exact sub_eq_zero.mpr (integral_translate hν x (T.value i j).continuous.measurable)

theorem center_scalar (hν : IsFreeBoundaryState betaChi ν) (T : Stencil) (R : ℕ) :
    (∫ σ, T.scalar ν R σ ∂ν.toMeasure) = 0 := by
  have hc (x : Site) (i : Fin 3) : Continuous (fun σ => T.localValue ν x σ i 1) :=
    ((T.value i 1).continuous.comp (continuous_shift x)).sub continuous_const
  have ht (x : Site) (i : Fin 3) := (hc x i).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have hi (x : Site) (i : Fin 3) : Integrable (fun σ => T.localValue ν (x+step i) σ i 1 -
      T.localValue ν (x-step i) σ i 1) ν.toMeasure :=
    (ht _ _).sub (ht _ _)
  have he (x : Site) :
      (∫ σ, ∑ i, (T.localValue ν (x+step i) σ i 1 -
        T.localValue ν (x-step i) σ i 1) ∂ν.toMeasure) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hi x i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_sub (ht _ _) (ht _ _), center_site hν,center_site hν,sub_zero]
  unfold Stencil.scalar Difference.primitive Difference.flux Difference.divergence
    Difference.delta Stencil.tensor
  rw [integral_const_mul, integral_neg, integral_finsetSum _ (fun r _ =>
    integrable_finsetSum Finset.univ fun i _ => hi (middle 1 r 0) i)]
  simp only [he, Finset.sum_const_zero,neg_zero,mul_zero]

theorem footprint {T : Stencil} {K : ℕ} (h : T.region ⊆ box K) (R : ℕ) :
    T.footprint R ⊆ box (2*R+K) := by
  intro x hx
  obtain ⟨r,hr,hi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hi
  have hr' := Finset.mem_range.mp hr
  apply Fintype.mem_piFinset.mpr
  intro k
  apply Finset.mem_Icc.mpr
  rcases Finset.mem_union.mp hi with hi|hi <;>
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi <;>
    have hy' := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (h hy) k) <;>
    simp only [middle,endPoint,step,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,
      Pi.smul_apply,Pi.single_apply] <;>
    simp only [nsmul_eq_mul] <;>
    split_ifs <;> omega

def extent (T : Stencil) (R K : ℕ) := 2*R + K + (2*(T.base-1)).natAbs

theorem stencil (hν : IsFreeBoundaryState betaChi ν) (T : ℕ → Stencil) (R K N : ℕ → ℕ)
    (hr : ∀ j, (T j).region ⊆ box (K j))
    (hn : Reach N) (hs : Shrinks (fun j => extent (T j) (R j) (K j)) N)
    (hp : ∀ u : ℝ, 0 < u → u ≤ 1 → ∃ C : ℝ, ∀ᶠ j in atTop,
      prediction ((T j).scalar ν (R j)) (radius N u j) ≤ C) :
    Control (fun j => (T j).mirror ν (R j)) 0 (fun j => extent (T j) (R j) (K j)) N where
  bounded j := .of_continuous ((T j).continuous_scalar ν _)
  support j := dependsOn_box_mono (Nat.le_add_right _ _)
    (((T j).depends_scalar ν _).mono (Finset.coe_subset.mpr (footprint (hr j) _)))
  axis _ := rfl
  center := .of_forall fun j => center_scalar hν (T j) _
  level := .of_forall fun j => by
    change -(extent (T j) (R j) (K j) : ℤ) ≤ 2 * ((T j).base - 1)
    unfold extent
    omega
  reach := hn
  shrinks := hs
  price := hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Prediction
end
