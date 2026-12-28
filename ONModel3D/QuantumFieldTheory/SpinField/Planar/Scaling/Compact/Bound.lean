module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Bound
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import Mathlib.MeasureTheory.Constructions.Pi

/-! Same-color comparison in arbitrary positive units. Shrinking probability
bumps at distinct centers transfer both inequalities to the separated kernel.
Only covariances between different slots need to converge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian
open NonGaussian.Pairing QFTInfra.Foundation
open Collision.Split (bump bump_at)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {M : MomentFamily 2} {K : Kernel 2} {n : ℕ}

private theorem component_smul (μ : FieldLaw 2) (c : ℝ) (l : Fin n → Fin 2)
    (f : Fin n → RealTest) :
    mixedMoment (μ.map fun ω => c • ω) (fun i => componentTest (l i) (f i)) =
    mixedMoment μ (fun i => componentTest (l i) (c • f i)) := by
  rw [mixedMoment_map_smul]
  simp only [mixedMoment, componentTest, map_smul, smul_eq_mul, Finset.prod_mul_distrib,
    Fin.prod_const, integral_const_mul]

private theorem rescale_bound (h : WordBound μ) {c : ℝ} (hc : 0 ≤ c) :
    WordBound (μ.map fun ω => c • ω) where
  projection he f := by
    rw [mixedMoment_map_smul, mixedMoment_map_smul, h.projection he f]
  comparison l f hf := by
    have he : axisKernel (μ.map fun ω => c • ω) f = axisKernel μ (fun i => c • f i) := by
      funext i j
      simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        axisKernel] using! component_smul μ c ![0,0] ![f i,f j]
    rw [component_smul, he]
    exact h.comparison l (f := fun i => c • f i) fun i x => mul_nonneg hc (hf i x)

/-- The unit may depend arbitrarily on the spacing. -/
theorem law_wordBound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (a : Spacing) : WordBound (law ν S z a) := by
  have h := Mesh.input_of_free hν
  let u := varianceUnit ν h.positive.twoPoint_nonneg
  rw [law_change ν hS u]
  exact rescale_bound (lattice_wordBound h.symmetric h.positive (opposite_of_free hν)
    (lattice_scaled hS u) a) (div_pos (z a).property (u a).property).le

theorem wordBound (h : Collision.Input ν S z μ Δ) : WordBound μ :=
  WordBound.of_tendsto h.limit (Eventually.of_forall (law_wordBound h.free h.raw z))

theorem kernel_nonneg (hm : RepresentsMoments μ M) (hs : RepresentsSeparated M K)
    (hb : WordBound μ) (l : Fin n → Fin 2) (x : Config 2 n) (hx : Function.Injective x) :
    0 ≤ K n l x :=
  ge_of_tendsto' (FirstZero.Ball.word_limit hm hs l hx
    (F := fun j i => bump (x i) j) Rotation.radius_tendsto fun j i => bump_at (x i) j) fun j =>
      (hb.comparison l (f := fun i => bump (x i) j) fun i => (bump_at (x i) j).nonneg).1

private theorem axis_limit
    (hu : ∀ f g : RealTest, (∫ ω, ω (componentTest 0 f) * ω (componentTest 0 g) ∂μ.toMeasure) =
      ∫ x : Point 2 × Point 2, powerKernel Δ x.1 x.2 * f x.1 * g x.2)
    {x y : Point 2} (hxy : x ≠ y) :
    Tendsto (fun j => ∫ ω, ω (componentTest 0 (bump x j)) * ω (componentTest 0 (bump y j))
      ∂μ.toMeasure) atTop (𝓝 (powerKernel Δ x y)) := by
  let G (u : Config 2 2) := powerKernel Δ (u 0) (u 1)
  have hc : ContinuousOn G {u | Function.Injective u} := by
    intro u hu
    have hne : u 0 ≠ u 1 := Function.Injective.ne hu zero_ne_one
    have hd : Continuous (fun v : Config 2 2 => v 0 - v 1) :=
      (continuous_apply 0).sub (continuous_apply 1)
    apply ContinuousAt.continuousWithinAt
    exact (radius_continuous.comp hd).continuousAt.rpow_const
      (.inl (radius_pos (sub_ne_zero.mpr hne)).ne')
  have hi : Function.Injective (![x,y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hxy
  refine (FirstZero.Ball.integrate_limit hc hi (F := fun j => ![bump x j,bump y j])
    Rotation.radius_tendsto ?_).congr fun j => ?_
  · intro j i
    fin_cases i <;> exact bump_at _ _
  · rw [hu]
    let P (u : Point 2 × Point 2) := powerKernel Δ u.1 u.2 * bump x j u.1 * bump y j u.2
    have he : (∫ u : Config 2 2, P (u 0, u 1)) = ∫ u, P u :=
      (volume_preserving_finTwoArrow (Point 2)).integral_comp' P
    simpa only [FirstZero.Ball.integrate, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, P, G, mul_assoc] using he

theorem kernel_le (hm : RepresentsMoments μ M) (hs : RepresentsSeparated M K)
    (hb : WordBound μ)
    (hu : ∀ f g : RealTest, (∫ ω, ω (componentTest 0 f) * ω (componentTest 0 g) ∂μ.toMeasure) =
      ∫ x : Point 2 × Point 2, powerKernel Δ x.1 x.2 * f x.1 * g x.2)
    (l : Fin n → Fin 2) (x : Config 2 n) (hx : Function.Injective x) :
    K n l x ≤ pairSum (sameColor l (fun i j => powerKernel Δ (x i) (x j))) Finset.univ := by
  let F (j : ℕ) (i : Fin n) := bump (x i) j
  let C (j : ℕ) := sameColor l (axisKernel μ (F j))
  let D := sameColor l (fun i k => powerKernel Δ (x i) (x k))
  have ht (s : Finset (Fin n)) :
      Tendsto (fun j => pairSum (C j) s) atTop (𝓝 (pairSum D s)) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with h0 | h
      · simp only [h0, pairSum_empty]
        exact tendsto_const_nhds
      have hi := s.min'_mem h
      simp only [pairSum_step _ hi s.min'_le]
      refine tendsto_finsetSum _ fun k hk => Tendsto.mul ?_ (ih _ (erase_pair_ssubset hi k))
      by_cases hl : l (s.min' h) = l k
      · simp only [C, D, sameColor, hl, ite_true]
        exact axis_limit hu (hx.ne (Finset.mem_erase.mp hk).1.symm)
      · simp only [C, D, sameColor, hl, ite_false]
        exact tendsto_const_nhds
  exact le_of_tendsto_of_tendsto
    (FirstZero.Ball.word_limit hm hs l hx (F := F) Rotation.radius_tendsto fun j i => bump_at (x i) j)
    (ht Finset.univ) (Eventually.of_forall fun j =>
      (hb.comparison l (f := F j) fun i => (bump_at (x i) j).nonneg).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
