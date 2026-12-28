module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Cube

/-!
# The unit stress representative

In each row, choose a positive physical width small enough both for
point splitting and for the desired support ratio. Then send the mesh
to zero. A single diagonal works simultaneously for normalization,
shrinking support and the cubic wall estimates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}
    {c : Part} {n k : ℕ → ℕ} {Z Y : Local c n}

variable {A : ℝ}

private theorem eventual_family (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : Single K Δ B G)
    (hc : ∀ H : ℕ, ∀ᶠ R : ℕ+ in atTop, ∀ k : ℕ,
      16 * R.val ≤ k → k ≤ H * (16 * R.val) → cube Δ B z c R k ≤ A) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ R : ℕ+, (j + 1) * (16 * R.val) ≤ n ∧
      Approximates ν z G c 1 j n (trial Δ B z c (mesh n) R) (1 / ((j : ℝ) + 1)) ∧
      ∀ k : ℕ, 16 * R.val ≤ k → k ≤ n → cube Δ B z c R k ≤ A := by
  let D : ℝ := ((j : ℝ) + 1) * 16
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, D * t < 1 := by
    have ht := (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).const_mul D
    rw [mul_zero] at ht
    exact ht.eventually_lt_const zero_lt_one
  have htp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hd, ha⟩ := (htp.and (he.and
    (trial_approximates_of_single hν hS h hT c j (show 0 < 1 / ((j : ℝ) + 1) by positivity)))).exists
  have ht' : 0 < t := ht
  obtain ⟨H, _, hH⟩ := fraction_covers tendsto_id ht'
  have hw := ((tendsto_spread ht').const_mul D).eventually_le_const hd
  filter_upwards [hw, ha, hH, (steps_grow ht').eventually (hc H),
    eventually_gt_atTop 0] with n hn hn' hcover hbound hp
  refine ⟨steps t n, ?_, hn', fun k hk hk' => hbound k hk (hk'.trans ?_)⟩
  · dsimp only [spread] at hn
    rw [mesh_val hp, ← div_eq_inv_mul, ← mul_div_assoc, div_le_iff₀
      (Nat.cast_pos.mpr hp : 0 < (n : ℝ)), one_mul] at hn
    unfold D at hn
    rw [mul_assoc] at hn
    exact_mod_cast hn
  · exact hcover.trans (Nat.mul_le_mul_left H ((le_max_right 1 _).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 16))))

theorem diagonal_eventually {P : ℕ → ℕ → Prop} (h : ∀ j : ℕ, ∀ᶠ i : ℕ in atTop, P j i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, P j (φ j) := by
  choose b hb using fun j => eventually_atTop.mp (h j)
  let φ : ℕ → ℕ := Nat.rec (b 0) (fun j i => max (i + 1) (b (j + 1)))
  refine ⟨φ, strictMono_nat_of_lt_succ fun j => ?_, fun j => hb j _ ?_⟩
  · exact (Nat.lt_succ_self (φ j)).trans_le (le_max_left _ _)
  · cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _

theorem BoundedCubes.standard_of_single (hc : BoundedCubes Δ B z c)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : Single K Δ B G) : ∃ A, Standard ν z G c A := by
  obtain ⟨A, hA, hbound⟩ := hc
  refine ⟨A, fun n hn => ?_⟩
  obtain ⟨φ, hφ, hp⟩ := diagonal_eventually
    (fun j => hn.eventually (eventual_family hν hS h hT hbound j))
  choose R hR hacc he using hp
  have hf : Family ν Δ B z G c (n ∘ φ) R := ⟨hR, hacc⟩
  refine ⟨φ, hφ, hf.localTrial, hf.localTrial.degree_of_cube hf.grows hA ?_, ?_, hf.presents⟩
  · refine Eventually.of_forall fun j k hk hk' => ?_
    rw [hf.prediction_eq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he j k hk hk') (by positivity)
  · refine Eventually.of_forall fun j => ?_
    rw [hf.prediction_eq]
    exact he j (n (φ j)) ((Nat.le_mul_of_pos_left _ (Nat.succ_pos j)).trans (hR j)) le_rfl

theorem BoundedCubes.standard (hc : BoundedCubes Δ B z c)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsConformalStressTensor μ K Δ B G T) : ∃ A, Standard ν z G c A :=
  hc.standard_of_single hν hS h (Single.of_tensor h hT)

/-- Both the cost of a representative and the correction to the
magnetic limit follow from first-wall control and null closure. -/
theorem identified_of_single (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : Single K Δ B G)
    (hc : PredictionComparison IsBoundedObservable) (hi : Shell.Initial Δ B z c)
    (hcl : ClosedAt ν (magneticTests z) c 3)
    (hv : ∃ p, 3 < p ∧ Visible ν z G c p) :
    ∃ p A, 3 < p ∧ Identified ν (magneticTests z) Δ c p A := by
  obtain ⟨p, hp, hvisible⟩ := hv
  obtain ⟨A, ha⟩ := (boundedCubes_of_single hν hS h hT hc hi hcl).standard_of_single hν hS h hT
  exact ⟨p, A, hp, hvisible.identified_of_ray ha hν hS h
    (fun ht => hT.continuous c _ (rayConfig_injective c ht)) (hT.ray c)⟩

theorem identified_of_visible (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hT : IsConformalStressTensor μ K Δ B G T)
    (hc : PredictionComparison IsBoundedObservable) (hi : Shell.Initial Δ B z c)
    (hcl : ClosedAt ν (magneticTests z) c 3)
    (hv : ∃ p, 3 < p ∧ Visible ν z G c p) :
    ∃ p A, 3 < p ∧ Identified ν (magneticTests z) Δ c p A :=
  identified_of_single hν hS h (Single.of_tensor h hT) hc hi hcl hv


end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
