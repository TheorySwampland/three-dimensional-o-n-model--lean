module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Hellinger
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Positivity

/-! Extension of the sparse record expectation in longitudinal-zero/sparse.md,
lines 74–85. The Hellinger bound first factors the reading through the
block coordinates. Clipping its real Lipschitz extension preserves the values
on that image and the original Lipschitz constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Real

variable {Ω E : Type*} [PseudoMetricSpace E]

private theorem bounded_extension {z : Ω → E} {G : Ω → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hb : ∀ x, |G x| ≤ 1)
    (hd : ∀ x y, dist (G x) (G y) ≤ K * dist (z x) (z y)) :
    ∃ F : E → ℝ, (∀ y, |F y| ≤ 1) ∧ LipschitzWith K.toNNReal F ∧ ∀ x, F (z x) = G x := by
  have hg : Function.FactorsThrough G z := by
    intro x y he
    have h := hd x y
    rw [he, dist_self, mul_zero] at h
    exact dist_le_zero.mp h
  let f := Function.extend z G (fun _ => 0)
  have he (x) : f (z x) = G x := hg.extend_apply _ x
  have hf : LipschitzOnWith K.toNNReal f (Set.range z) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [he, he, Real.coe_toNNReal _ hK]
    exact hd x y
  obtain ⟨g, hL, hfg⟩ := hf.extend_real
  refine ⟨fun y => min (max (g y) (-1)) 1, ?_, (hL.max_const (-1)).min_const 1, ?_⟩
  · intro y
    exact abs_le.mpr ⟨le_min (le_max_right _ _) (neg_le_self zero_le_one), min_le_right _ _⟩
  · intro x
    dsimp only
    rw [← hfg (Set.mem_range_self x), he, max_eq_left (abs_le.mp (hb x)).1,
      min_eq_left (abs_le.mp (hb x)).2]

variable {I : Type*} [Fintype I] [DecidableEq I] {p η t R a : ℝ}

theorem abs_record_expectation_le (hp : p ∈ Set.Icc 0 1) {P : I → ℝ}
    (hP : ∀ i, P i ∈ Set.Icc 0 1) (h : (I → Record) → ℝ) (hh : ∀ ω, |h ω| ≤ 1) :
    |∑ ω, recordWeight p P ω * h ω| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (sum_recordWeight p P).le)
  refine Finset.sum_le_sum fun ω _ => ?_
  have hn := recordWeight_nonneg hp hP ω
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (hh ω)

theorem exists_record_extension {u : Ω → EuclideanSpace ℝ I} {z : Ω → E}
    (hη : 0 < η) (ht : 0 < t) (htR : t ≤ R)
    (hu : ∀ x i, a + R * u x i ∈ Set.Icc η (1 - η))
    (hd : ∀ x y, dist (u x) (u y) ≤ dist (z x) (z y))
    (h : (I → Record) → ℝ) (hh : ∀ ω, |h ω| ≤ 1) :
    ∃ F : E → ℝ, (∀ y, |F y| ≤ 1) ∧ LipschitzWith (2 * √(2/η) * t).toNNReal F ∧
      ∀ x, F (z x) = ∑ ω, recordWeight (t^2/R^2) (fun i => a + R * u x i) ω * h ω := by
  have hR := ht.trans_le htR
  have hp : t^2/R^2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity : 0 < R^2)).mpr (pow_le_pow_left₀ ht.le htR 2)⟩
  have hsub : Set.Icc η (1-η) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc hη.le (sub_le_self _ hη.le)
  refine bounded_extension (z := z) (K := 2 * √(2/η) * t)
    (G := fun x => ∑ ω, recordWeight (t^2/R^2) (fun i => a + R * u x i) ω * h ω)
    (by positivity) (fun x => abs_record_expectation_le hp (fun i => hsub (hu x i)) h hh) ?_
  intro x y
  rw [Real.dist_eq]
  refine (abs_record_expectation_sub_le hη ht htR (hu x) (hu y) h hh).trans ?_
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hd x y)) (by positivity)
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (u x - u y)), EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
