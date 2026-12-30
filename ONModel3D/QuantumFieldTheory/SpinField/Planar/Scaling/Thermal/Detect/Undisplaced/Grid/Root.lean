module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control

/-! The root of a regular table is measurable and has all moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Grid

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Grid

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {ν : Law}
    {M : ℝ} {D : Ω → Table I}

theorem Regular.measurable_strain {r : ℕ} {a B : ℝ} {T : Table I}
    (h : Regular β ν r a B T) (M : ℝ) (c : Part) : Measurable (Grid.strain ν M c T) := by
  classical
  have hm (n) : Measurable fun y => chain ν M c T y n := by
    unfold chain
    refine measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ => ?_))
    by_cases hi : Included T M n i
    · simp only [hi, ite_true]
      exact Finset.measurable_fun_sum _ fun b _ => measurable_const.mul
        (Posterior.measurable_mixed ν (fun k => (h.signal ν (Or.inl rfl) k).measurable)
          (fun j d u => (h.velocity j d u).measurable) n i b)
    · simp only [hi, ite_false]
      exact measurable_const
  exact (hm 2).add (hm 3)

end

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

variable {I : Type} [Fintype I] {ν μ : Law} {r : ℕ} {T : Table I} {a B M : ℝ}

namespace Regular
open Stress.Fixed.Construction.Mesh.Grid.Regular

theorem support_root (h : Regular β ν r a B T) (M : ℝ) (c : Part) :
    DependsOn (root ν M c T) (box r : Set Site) := by
  intro σ τ he
  refine integral_congr_ae (.of_forall fun ξ => congrArg (Grid.strain ν M c T) ?_)
  funext u
  exact congrArg (· + ξ u) (h.support u he)

theorem measurable_root (h : Regular β ν r a B T) (M : ℝ) (c : Part) :
    Measurable (root ν M c T) := by
  have hm : Measurable fun p : SpinConfiguration 2 × (I × Fin 2 → ℝ) => Grid.report T p.1 p.2 :=
    Measurable.of_eval fun u =>
      (((h.signal ν (Or.inl rfl) u).measurable).comp measurable_fst).add
        ((measurable_pi_apply _).comp measurable_snd)
  exact (((h.measurable_strain M c).comp hm).stronglyMeasurable.integral_prod_right'
    (ν := noise I)).measurable

theorem root_sq (h : Regular β ν r a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (c : Part) (σ : SpinConfiguration 2) :
    (root ν M c T σ) ^ 2 ≤ (factor a B M I) ^ 2 *
      (1 + twelfth (fun u => T.signal u σ) + Fintype.card (I × Fin 2) * noiseMoment) := by
  let f := fun ξ => Grid.strain ν M c T (Grid.report T σ ξ)
  let x := fun u => T.signal u σ
  let W := fun ξ : I × Fin 2 → ℝ => (factor a B M I) ^ 2 *
    (1 + twelfth x + twelfth ξ)
  have hm : Measurable f := (h.measurable_strain M c).comp
    (Measurable.of_eval fun u => measurable_const.add (measurable_pi_apply u))
  have hw (ξ) : (f ξ) ^ 2 ≤ W ξ := by
    let _ : Nonempty I := ⟨T.root⟩
    have hb := strain_bound h ha hB hM c (Grid.report T σ ξ)
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans ?_
    rw [mul_pow, ← pow_mul]
    unfold W factor
    rw [mul_pow (_ * _ * _), ← pow_mul, mul_assoc (_ ^ 2) (_ ^ _)]
    exact mul_le_mul_of_nonneg_left (size_six x ξ) (sq_nonneg _)
  have hi : Integrable W (noise I) :=
    ((integrable_const (1 + twelfth x)).add (noise_integral I).1).const_mul _
  have hs := hi.mono_nonneg (f := fun ξ => (f ξ) ^ 2)
    (hm.pow_const 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _) (.of_forall hw)
  have hf := ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hs).integrable
    (by norm_num)
  refine (sq_average_le hf hs).trans ((integral_mono hs hi hw).trans_eq ?_)
  unfold W
  rw [integral_const_mul, integral_add (integrable_const _) (noise_integral I).1,
    integral_const, probReal_univ, one_smul, (noise_integral I).2]

end Regular

end

section

variable {β : ℝ}

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law} {r p : ℕ} {a B : ℝ}

theorem Regular.twelfth_lp (hT : Regular β ν r a B T)
    (ha : 0 < a) (hp : 1 ≤ p) (hμ : Input β ν r μ) :
    MemLp (fun σ => twelfth (fun u => T.signal u σ)) p μ.toMeasure ∧
      lpNorm (fun σ => twelfth (fun u => T.signal u σ)) p μ.toMeasure ≤
        Fintype.card (I × Fin 2) * powerPrice a B p := by
  have hc (u) := signal_power (hT.signal μ hμ u) ha hp
  have h' := lpNorm_sum_le (s := Finset.univ) (fun u _ => (hc u).1)
    (by exact_mod_cast hp : 1 ≤ (p : ℝ≥0∞))
  have hb := h'.trans (Finset.sum_le_sum fun u _ => (hc u).2)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
  refine ⟨memLp_finsetSum _ (fun u _ => (hc u).1), ?_⟩
  have he : (fun σ => twelfth (fun u => T.signal u σ)) =
      ∑ u, fun σ => T.signal u σ ^ 12 := by
    funext σ
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact hb

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Grid
end
