module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary.Average
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Enhance.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal.Result
import Mathlib.Tactic

/-! Passing the real wall comparison and empty-axis identities from the
enlarged sphere graph to an arbitrary finite family of free signs. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary

open ExternalField Filter LeeYang
open scoped Topology

variable {N : ℕ+} {K : Type} [Fintype K] {β : ℝ} {a : Fin N}
    {Λ : Finset Site} {w : Profile N} {J : K → ↥Λ → ℝ}

private theorem pair_aux {I : Type} [Fintype I] {H : (I → Spin N) → ℝ}
    (had : Admits a H) (x y : I) : 0 ≤ mean H (fun σ => bias x a σ * bias y a σ) := by
  classical
  have hc (i : I) : beam (Pi.single i 1) a ∈ causal I a := by
    refine ⟨rfl, fun j => ?_⟩
    have hz : ∑ k ∈ Finset.univ.erase a, beam (Pi.single i 1) a (some (j,k)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk => by simp [beam_some, Finset.ne_of_mem_erase hk]
    rw [hz, beam_some, ite_eq_left rfl]
    exact ⟨by rw [Pi.single_apply]; split <;> simp, sq_nonneg _⟩
  have hs (i : I) (σ : I → Spin N) : signal a (beam (Pi.single i 1) a) σ =
      ((0:ℝ):ℂ) - Complex.I * (bias i a σ : ℂ) := by
    rw [signal_projection, projection_single, phase, ite_eq_left rfl, Complex.ofReal_zero,
      zero_sub, neg_mul]
    rfl
  have h := had.compare (hc x) (hc y) (X := fun _ => 0) (U := fun _ => 0)
    continuous_const (continuous_bias x a) continuous_const (continuous_bias y a) (hs x) (hs y)
  rw [covariance, covariance, Signal.mean_bias had x] at h
  simpa [mean] using h

theorem mean_zero (hβ : 0 ≤ β) (hw : ∀ x, w x a = 0) (hJ : ∀ k i, 0 ≤ J k i)
    (x : ↥Λ) : mean (Wire.action β a Λ w J) (bias x a) = 0 := by
  refine tendsto_nhds_unique (mean_limit β a Λ w J (continuous_bias x a)) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  exact (Signal.mean_bias (admits hβ hw hJ (Nat.cast_nonneg n)) (.inl x)).symm

theorem pair_nonneg (hβ : 0 ≤ β) (hw : ∀ x, w x a = 0) (hJ : ∀ k i, 0 ≤ J k i)
    (x y : ↥Λ) : 0 ≤ Wire.pair (Wire.action β a Λ w J) a x y := by
  refine ge_of_tendsto (mean_limit β a Λ w J
    ((continuous_bias x a).fun_mul (continuous_bias y a))) (.of_forall fun n => ?_)
  exact pair_aux (admits hβ hw hJ (Nat.cast_nonneg n)) (.inl x) (.inl y)

theorem bound (hβ : 0 ≤ β) (hw : ∀ x, w x a = 0) (hJ : ∀ k i, 0 ≤ J k i) :
    Signal.Bound a (Wire.action β a Λ w J) := by
  intro j haj S y hy b t ht x k
  have hf := Signal.continuous_wall a j S b y t
  have hz := Denominator.nonzero (wire_continuous β a Λ w J) hf (Signal.wall_im a j S b y ht)
  have havg := avg_limit β a Λ w J hf
    (Complex.continuous_ofReal.comp (continuous_bias x k)) hz
  have hmean := (Complex.continuous_ofReal.tendsto _).comp
    (mean_limit β a Λ w J (continuous_bias x k))
  have hsum := tendsto_finsetSum S fun i _ => mean_limit β a Λ w J
    ((continuous_bias x a).fun_mul (continuous_bias i a))
  refine le_of_tendsto_of_tendsto ((havg.sub hmean).norm.pow 2)
    (hsum.const_mul (12 * (|b|+1)^2 * S.card)) (.of_forall fun n => ?_)
  let e : ↥Λ ↪ ↥Λ ⊕ K := Function.Embedding.inl
  have hn := Signal.bound (admits hβ hw hJ (Nat.cast_nonneg n)) j haj
    (S.map e) (e y) (Finset.mem_map_of_mem e hy) b t ht (e x) k
  have he : Beam.wall a j (S.map e) b (e y) t = includeLeft K (Beam.wall a j S b y t) := by
    funext σ
    rw [Beam.wall, Finset.sum_map]
    rfl
  rw [he, Finset.card_map, Finset.sum_map] at hn
  exact hn

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary
