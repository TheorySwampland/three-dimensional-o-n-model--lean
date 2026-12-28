module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Gram

/-!
# A split pair next to reflected magnetic words
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {V : Local c n} {Δ p B ρ ε : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2}

open Shell.Visitor (points_distinct eventually_zone split_eq)

theorem points_eventually (hi : Function.Injective (Fin.cons x y)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : Index, Function.Injective (points t (x,y) i) := by
  obtain ⟨J,hJ⟩ := (eventually_zone (p := (x,y)) tendsto_id hi).exists
  filter_upwards [points_distinct m J] with t ht using ht (x,y) hJ.self_of_nhds

theorem points_above (hx : ρ/2 < x 0) (hy : ∀ j, ρ/2 < y j 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : Index, ∀ j, ρ/2 < points t (x,y) i j 0 := by
  refine eventually_all.mpr fun i => ?_
  let v (t : ℝ) := (Real.sqrt 2 * t) • dir i
  have hv : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    have ht := (show Continuous v by unfold v; fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)
    simpa [ContinuousWithinAt,v] using ht
  have hv' := tendsto_pi_nhds.mp hv 0
  filter_upwards [((tendsto_const_nhds (x := x 0)).add hv').eventually_const_lt
      (show ρ / 2 < x 0 + (0 : Point 2) 0 by simpa using hx),
    ((tendsto_const_nhds (x := x 0)).sub hv').eventually_const_lt
      (show ρ / 2 < x 0 - (0 : Point 2) 0 by simpa using hx)] with t hp hm j
  cases j using Fin.cases with
  | zero => exact hp
  | succ j =>
    cases j using Fin.cases with
    | zero => exact hm
    | succ j => exact hy j

theorem magnetic_permute (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (l : Fin m → Fin 2) (hy : Function.Injective y) (e : Equiv.Perm (Fin m)) :
    K m (l ∘ e) (y ∘ e) = K m l y := by
  exact (congrFun (magneticExtension_spin K m (l ∘ e)) (y ∘ e)).symm.trans
    (((magneticExtension_conformal hν hS h).permutation m (.inl ∘ l) y hy e).trans
      (congrFun (magneticExtension_spin K m l) y))

theorem magnetic_prefix (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {k : ℕ}
    (u : Fin k → Fin 2) (l : Fin m → Fin 2) (z : Config 2 k) (A : Tensor) (B : ℝ)
    (hi : Function.Injective (Fin.cons x (Fin.append z y))) :
    Tendsto (fun t => ∑ i : Index,
      Insertion.Radial.coefficient Δ B (Real.sqrt 2*t) A i *
      K (k+(m+2)) (Fin.append u (labels l i)) (Fin.append z (points t (x,y) i)))
      (𝓝[>] 0) (𝓝 (Visitor.pure K Δ B (k+m) A (Fin.append u l) x (Fin.append z y))) := by
  have hs := (Shear.single_of_scaling hν hS h A B (Fin.append u l)
    (p := (x,Fin.append z y)) hi).comp
      (UniqueCFT.tendsto_pos_mul_zero (by positivity : 0 < Real.sqrt 2))
  apply hs.congr'
  filter_upwards [points_eventually hi] with t ht
  refine (split_eq K Δ B t A (Fin.append u l) (x,Fin.append z y)).trans ?_
  refine Finset.sum_congr rfl fun i _ => congrArg
    (Insertion.Radial.coefficient Δ B (Real.sqrt 2*t) A i * ·) ?_
  have he := magnetic_permute hν hS h (labels (Fin.append u l) i) (ht i) (across k m)
  exact he.symm.trans (congrArg₂ (K (k+(m+2)))
    (across_apply u (color i) (color i) l)
    (across_apply z (x + (Real.sqrt 2 * t) • dir i) (x - (Real.sqrt 2 * t) • dir i) y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
