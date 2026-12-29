module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Domination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Twist
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Specification
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The row and the compact table at the same temperature share one
specification inside the heated box and one comparison constant. The
constant is common to every temperature and every support radius. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate
open Detect (Row gibbsAverage gibbsAverage_finite bounded_update)
open Dose.Prediction (Apart family)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology ProbabilityTheory

variable {b C : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem shifted {F : Observable} (hf : Measurable F) (a : Site) (D : Finset Site) :
    (∫ σ, F (shift a σ) ∂(volumeLaw b (move a D) 0 (exterior 0)).toMeasure) =
      ∫ σ, F σ ∂(volumeLaw b D 0 (exterior 0)).toMeasure := by
  have he := XY.translate_free_volume (N := 2) b a D (exterior 0)
  rw [show shift a (exterior (N := 2) 0) = exterior 0 from rfl] at he
  rw [← he,StatisticalMechanics.translate,ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_shift a).measurable.aemeasurable hf.aestronglyMeasurable]

private theorem local_shift {I : Type} {z : I → Site} {r : I → ℕ} {F : I → Observable}
    (hd : ∀ i, DependsOn (F i) (box (r i) : Set Site)) (i : I) :
    DependsOn (fun σ => F i (shift (z i) σ)) (move (z i) (box (r i)) : Set Site) :=
  fun _ _ hh => hd i fun _ hu => hh _ ((mem_move _ _).mpr hu)

private theorem row_interior (hC : 0 < C)
    (hc : ∀ n : ℕ, 0 < n → Cost b (box (4*n)) (box n) (cubeWall (4*n)) C)
    (hν : Row b ν) (V : Finset Site) : Interior b V C ν := by
  refine ⟨fun Λ _ X H hX hH he => Detect.integral_gibbsAverage_mul hν.gibbs hX hH he,?_⟩
  intro I _ z r hr hz _ F hf hd
  have ht := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν.free
  have hb := limit_estimate hν.pos.le (fun m => ⟨0,origin_mem m⟩) (C := fun _ : I => C)
    (fun _ => hC) ht (μ := fun i => volumeLaw b (move (z i) (box (4 * r i))) 0 (exterior 0))
    (fun _ => tendsto_const_nhds) (family hz hr)
    (Eventually.of_forall fun _ _ => Set.inter_subset_left)
    (Eventually.of_forall fun _ i => (hc _ (hr i)).move_by (z i))
    (F := fun i σ => F i (shift (z i) σ)) (fun i => (hf i).translate (z i)) (local_shift hd)
  rw [Finset.prod_mul_distrib]
  exact hb.trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
    shifted (hf i).1.abs (z i) (box (4 * r i))))

variable {T : ℕ → ℝ} {M R : ℕ} {t : ℝ}

private theorem table_kernel (hν : IsFreeBoundaryState betaChi ν) (T : ℕ → ℝ) (M R : ℕ) (t : ℝ) :
    specification 2 (temperature betaChi T R t) (box (M*R)) ∘ₘ (Dose.table ν T M R t).toMeasure =
      (Dose.table ν T M R t).toMeasure := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_specification _ _ _ (f.integrable _)]
  let F : C(SpinConfiguration 2,ℝ) := f.toContinuousMap
  have h := Dose.resample_table hν T M R t F
  simp only [← integral_updateLaw] at h
  exact h.symm

private theorem average_mul {X H : Observable} {Λ : Finset Site} (hX : IsBoundedObservable X)
    (hH : IsBoundedObservable H) (he : ∀ σ η, H (fillRegion Λ σ η) = H σ)
    (σ : SpinConfiguration 2) :
    gibbsAverage b Λ (fun τ => X τ * H τ) σ = gibbsAverage b Λ X σ * H σ := by
  simp only [gibbsAverage_finite hX.1,gibbsAverage_finite (hX.mul hH).1,
    ← integral_patternLaw,he,integral_mul_const]

private theorem table_interior (hC : 0 < C)
    (hc : ∀ n : ℕ, 0 < n → Cost (temperature betaChi T R t) (box (4*n)) (box n) (cubeWall (4*n)) C)
    (hν : IsFreeBoundaryState betaChi ν)
    (hb : temperature betaChi T R t ∈ Set.Icc 0 betaChi) :
    Interior (temperature betaChi T R t) (box (M*R)) C (Dose.table ν T M R t) := by
  let β := temperature betaChi T R t
  let V := box (M*R)
  let τ := Dose.table ν T M R t
  have hu (Y : Observable) (hY : IsBoundedObservable Y) :
      (∫ σ, gibbsAverage β V Y σ ∂τ.toMeasure) = ∫ σ, Y σ ∂τ.toMeasure := by
    have h := integral_specification β V τ
      (hY.integrable ⟨specification 2 β V ∘ₘ τ.toMeasure,inferInstance⟩)
    rw [table_kernel hν T M R t] at h
    exact h.symm
  refine ⟨fun Λ hΛ X H hX hH he => ?_,fun {I} _ z r hr hz hV F hf hd => ?_⟩
  · have h₁ := hu _ ((bounded_update (β := β) hX Λ).mul hH)
    have h₂ := hu _ (hX.mul hH)
    have hw : (fun σ => gibbsAverage β Λ X σ * H σ) =
        gibbsAverage β Λ (fun σ => X σ * H σ) :=
      funext fun σ => (average_mul hX hH he σ).symm
    rw [hw,Detect.gibbsAverage_tower hΛ (hX.mul hH)] at h₁
    rw [hw]
    exact h₁.symm.trans h₂
  have hd' : 0 ≤ t / T R := by
    have := hb.2
    unfold temperature at this
    linarith only [this]
  have h := table_estimate (M := M) hν hb.1 hd' (family hz hr)
    (fun i => Finset.sdiff_subset.trans (hV i)) (C := fun _ => C) (fun _ => hC)
    (fun i => (hc _ (hr i)).move_by (z i)) (F := fun i σ => F i (shift (z i) σ))
    (fun i => (hf i).translate (z i)) (local_shift hd)
  rw [Finset.prod_mul_distrib]
  exact h.trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
    shifted (hf i).1.abs (z i) (box (4 * r i))))

private theorem cube_products (hC : 0 < C)
    (hc : ∀ n : ℕ, 0 < n → Cost b (box (4*n)) (box n) (cubeWall (4*n)) C)
    (hb : 0 ≤ b) (n : ℕ) : Products b (box (4*n)) C (Detect.freeCube b n) := by
  intro I _ z r hr hz hV F hf hd
  have H : Family (box (4*n)) (fun i => move (z i) (box (4 * r i)))
      (fun i => move (z i) (box (r i))) (fun i => move (z i) (cubeWall (4 * r i))) :=
    ⟨hV,Dose.Prediction.disjoint hz,fun i => Finset.map_subset_map.mpr (Cut.box_subset (by omega)),
      fun _ => Finset.map_subset_map.mpr Finset.sdiff_subset,
      fun i => (Finset.disjoint_map _).mpr (cube_disjoint (hr i)),
      fun i => Finset.inter_subset_left.trans (moved_inside _ (by have := hr i; omega))⟩
  have h := H.bounded_estimate hb ⟨0,origin_mem _⟩ (C := fun _ => C) (fun _ => hC)
    (fun i => (hc _ (hr i)).move_by (z i)) (F := fun i σ => F i (shift (z i) σ))
    (fun i => (hf i).translate (z i)) (local_shift hd)
  rw [Finset.prod_mul_distrib]
  exact h.trans_eq (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ =>
    shifted (hf i).1.abs (z i) (box (4 * r i))))

variable {V : Finset Site} {μ : ProbabilityMeasure (SpinConfiguration 2)} {D : ℝ}

theorem Products.weaken (h : Products b V C μ) (hC : 0 ≤ C) (hD : C ≤ D) : Products b V D μ :=
  fun _ _ z r hr hz hV F hf hd => (h z r hr hz hV F hf hd).trans
    (Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hC (integral_nonneg fun _ => abs_nonneg _))
      fun _ _ => mul_le_mul_of_nonneg_right hD (integral_nonneg fun _ => abs_nonneg _))

theorem Interior.weaken (h : Interior b V C μ) (hC : 0 ≤ C) (hD : C ≤ D) : Interior b V D μ :=
  ⟨h.update,h.product.weaken hC hD⟩

/-- One constant for all rows, all free cubes and all compact tables. -/
theorem interiors (h : Current.BoundedTwist) : ∃ C : ℝ, 1 ≤ C ∧
    (∀ b ∈ Set.Icc 0 betaChi, ∀ n, Products b (box (4*n)) C (Detect.freeCube b n)) ∧
    (∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ V, Interior β V C ν) ∧
    ∀ (ν : ProbabilityMeasure (SpinConfiguration 2)), IsFreeBoundaryState betaChi ν →
      ∀ (T : ℕ → ℝ) (M R : ℕ) (t : ℝ), temperature betaChi T R t ∈ Set.Icc 0 betaChi →
        Interior (temperature betaChi T R t) (box (M*R)) C (Dose.table ν T M R t) := by
  obtain ⟨C,hC,hc⟩ := heatedPinning h
  refine ⟨max 1 C,le_max_left _ _,fun b hb n => ?_,fun β ν hν V => ?_,fun ν hν T M R t ht => ?_⟩
  · exact (cube_products hC (fun n hn => (hc b hb.1 hb.2 n hn).1) hb.1 n).weaken hC.le
      (le_max_right _ _)
  · exact (row_interior hC (fun n hn => (hc β hν.pos.le hν.le n hn).1) hν V).weaken hC.le
      (le_max_right _ _)
  exact (table_interior hC (fun n hn => (hc _ ht.1 ht.2 n hn).1) hν ht).weaken hC.le
    (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
