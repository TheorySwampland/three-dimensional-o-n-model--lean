module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound

/-!
# Spectator derivatives under one point splitting

Apply the independent-width theorem at one tensor. Reindexing by an
equality of lengths carries labels, points and tangent vectors through
the same cast. Distinctness supplies a neighborhood on which the
canonical mixed word is the limit of the packed readings.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Multiple.Expansion.Compact (packed)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {k m n : ℕ}
    {A : Tensor} {y : Config 2 (n+1)}

private theorem expand_direction (D : Config 2 m →L[ℝ] ℝ) (u : Config 2 m) :
    D u = ∑ i, ∑ j, u i j * D (Pi.single i (Pi.single j 1)) := by
  calc
    _ = ∑ i, D (Pi.single i (u i)) := by rw [← map_sum, Finset.univ_sum_single]
    _ = _ := Finset.sum_congr rfl fun i _ =>
      (ward_directional (D.comp (ContinuousLinearMap.single ℝ (fun _ : Fin m => Point 2) i))
        (u i)).symm

/-- An arbitrary directional derivative is a finite sum of the partial
derivatives controlled by the independent-width convergence theorem. -/
theorem packed_fderiv (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (P : Fin k → Tensor) (l : Fin m → Fin 2)
    {v : Config 2 (k+m)} (hv : Function.Injective v) (u : Config 2 (k+m)) :
    Tendsto (fun w => fderiv ℝ (packed K Δ B P w l) v u) (Multiple.positive k)
      (𝓝 (fderiv ℝ (Multiple.limit K Δ B P l) v u)) := by
  have hi : ∀ y ∈ ({v} : Set (Config 2 (k+m))), Function.Injective y := by simpa using hv
  simp only [expand_direction _ u]
  refine tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => ?_
  exact ((Multiple.derivatives hν hS h ht B P l [(i,j)] isCompact_singleton hi).tendsto_at
    (Set.mem_singleton v)).const_mul _

/-- Rewriting the length of a word changes both the evaluation point and
the direction of a derivative by the same index cast. -/
theorem cast_fderiv (e : m = n) (F : Config 2 m → ℝ) (v u : Config 2 n) :
    fderiv ℝ (fun q => F (q ∘ finCongr e)) v u =
      fderiv ℝ F (v ∘ finCongr e) (u ∘ finCongr e) := by
  subst n
  rfl

theorem word_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (hA : A.IsSymm) (l : Fin n → Fin 2) (hy : Function.Injective y) :
    word (Multiple.kernel ν z Δ B) A l y =
      Multiple.limit K Δ B (fun _ : Fin 1 => A) l (y ∘ finCongr (Nat.add_comm 1 n)) := by
  let e := finCongr (Nat.add_comm 1 n)
  let P := fun _ : Fin 1 => A
  have he : Fin.cons (.inr A) (.inl ∘ l) ∘ e = Multiple.arrange P l := by
    funext i
    cases i using Fin.addCases with
    | left j =>
      rw [Multiple.arrange, Fin.append_left]
      fin_cases j
      rfl
    | right j =>
      have hs : e (Fin.natAdd 1 j) = j.succ := by
        apply Fin.ext
        simp [e]
      rw [Multiple.arrange, Fin.append_right, Function.comp_apply, hs, Fin.cons_succ]
  have hp : Splitting.symmetricPart ∘ P = P := funext fun _ => Shear.Single.symm_part hA
  rw [word, ← Multiple.kernel_reindex ν z Δ B _ y e, he,
    Multiple.kernel_arrange hν hS h ht B P l (hy.comp e.injective), hp]

theorem pairValue_packed (K : Kernel 2) (Δ B t : ℝ) (A : Tensor) (l : Fin n → Fin 2) :
    pairValue K Δ B t A l = fun y =>
      packed K Δ B (fun _ : Fin 1 => A) (fun _ => t) l (y ∘ finCongr (Nat.add_comm 1 n)) := by
  funext v
  have he : (v ∘ finCongr (Nat.add_comm 1 n)) ∘ Fin.natAdd 1 = Fin.tail v := by
    funext j
    have hs : finCongr (Nat.add_comm 1 n) (Fin.natAdd 1 j) = j.succ := by
      apply Fin.ext
      simp
    rw [Function.comp_apply, Function.comp_apply, hs]
    rfl
  rw [packed, he]
  simp only [Multiple.split, pairValue, pairPoints]
  rfl

/-- The directional derivative also converges when the head moves. -/
theorem pair_fderiv (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (hA : A.IsSymm) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (u : Config 2 (n+1)) :
    Tendsto (fun t => fderiv ℝ (pairValue K Δ B t A l) y u) (𝓝[>] (0:ℝ))
      (𝓝 (fderiv ℝ (word (Multiple.kernel ν z Δ B) A l) y u)) := by
  let e := Nat.add_comm 1 n
  let P := fun _ : Fin 1 => A
  have hm : word (Multiple.kernel ν z Δ B) A l =ᶠ[𝓝 y]
      fun v => Multiple.limit K Δ B P l (v ∘ finCongr e) :=
    ((Fixed.Construction.isOpen_injective_config (n+1)).eventually_mem (x := y) hy).mono
      fun _ hv => word_limit hν hS h ht B hA l hv
  rw [hm.fderiv_eq, cast_fderiv]
  simp only [pairValue_packed, cast_fderiv]
  exact (packed_fderiv hν hS h ht B P l (hy.comp (finCongr e).injective)
    (u ∘ finCongr e)).comp (Multiple.tendsto_equal 1)

theorem pair_value (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (hA : A.IsSymm) (l : Fin n → Fin 2) (hy : Function.Injective y) :
    Tendsto (fun t => pairValue K Δ B t A l y) (𝓝[>] (0:ℝ))
      (𝓝 (word (Multiple.kernel ν z Δ B) A l y)) := by
  rw [word_limit hν hS h ht B hA l hy]
  simp only [pairValue_packed]
  exact (Multiple.packed_tendsto hν hS h ht B (fun _ : Fin 1 => A) l
    (hy.comp (finCongr (Nat.add_comm 1 n)).injective)).comp (Multiple.tendsto_equal 1)

/-- The exterior magnetic action differentiates only an original slot.
The velocity and its divergence are both evaluated at its fixed center. -/
theorem pair_localAction (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (hA : A.IsSymm) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (V : Point 2 → Point 2) (j : Fin n) :
    Tendsto (fun t => Single.localAction Δ (pairValue K Δ B t A l) y V j.succ) (𝓝[>] (0:ℝ))
      (𝓝 (Single.localAction Δ (word (Multiple.kernel ν z Δ B) A l) y V j.succ)) :=
  (pair_fderiv hν hS h ht B hA l hy (Pi.single j.succ (V (y j.succ)))).add
    ((pair_value hν hS h ht B hA l hy).const_mul (Δ/3 * ∑ b, jac V (y j.succ) b b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.StressAction
end
