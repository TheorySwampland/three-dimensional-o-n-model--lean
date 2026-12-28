module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Uniform

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Limit

/-!
# Control of reflected stencils on fixed-ratio shells

The continuum bound is uniform over the whole half-line q ≥ 32. It is
transferred on each compact interval of q by the magnetic four-point
limit, with the same constant for every compact interval.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction Stress.Geometry QFTInfra.CFT Insertion.Radial
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}

/-- A single radial square at half-width 1/2 controls every sufficiently
distant planar measurement. Both coordinates refer to the same kernel. -/
theorem plane_upper_of_four (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : G.IsConformal (fun _ => Δ)) (hm : Plane.MatchesFour G K)
    (B : ℝ) (A : Tensor) {q : ℝ} (hq : 32 ≤ q) :
    q ^ 3 * Real.sqrt (planePair K Δ B A q (Real.sqrt 2)) ≤
      8 * Real.sqrt (profile G Δ B A A (1 / 2 * (1 / 2))) := by
  have hs : Real.sqrt 2 < 2 := by norm_num [Real.sqrt_lt]
  have hq' : Real.sqrt 2 < q := by linarith
  have hq'' : 0 < q := by linarith
  have hp : 0 < 2 / q * Real.sqrt 2 := by positivity
  have hl : 2 / q * Real.sqrt 2 ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq'']
    linarith
  rw [Plane.plane_rescale h.primary (by positivity) hq']
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  exact (Plane.packet_le_of_four hν hS h hc hm (B := B) A hp hl).trans
    (Plane.profile_le_of_limit hc (Shear.profile_of_scaling hν hS h hc hm A B)
      (mul_pos hp hp)
      (mul_self_le_mul_self hp.le hl) one_half_pos le_rfl)

theorem plane_upper (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    {A : Tensor} (_ha : A.IsSymm) {q : ℝ} (hq : 32 ≤ q) :
    q ^ 3 * Real.sqrt (planePair K Δ B A q (Real.sqrt 2)) ≤
      8 * Real.sqrt (profile G Δ B A A (1 / 2 * (1 / 2))) :=
  plane_upper_of_four hν hS h ht.conformal (ht.magnetization 4) B A hq

/-- The threshold in R may depend on the chosen scale ratio L. The
constant is independent of L and of all the intermediate radii. -/
theorem template_mirror_bound_of_four (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : G.IsConformal (fun _ => Δ)) (h4 : Plane.MatchesFour G K) (B : ℝ)
    (c : Part) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ L : ℕ, ∀ᶠ R : ℕ+ in atTop, ∀ k : ℕ,
      2 * (16 * R.val) ≤ k → k ≤ L * (16 * R.val) →
        (k : ℝ) ^ 3 * mirror ν (template Δ B z R (polarization c)) k ≤ E := by
  let D := 8 * Real.sqrt (profile G Δ B (polarization c) (polarization c) (1 / 2 * (1 / 2)))
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D + 1, by positivity, fun L => ?_⟩
  by_contra hn
  rw [not_eventually, frequently_atTop] at hn
  push Not at hn
  choose R hR k hk hl ho using fun j : ℕ => hn j.succPNat
  have hRt : Tendsto R atTop atTop := by
    refine tendsto_atTop.mpr fun t => ?_
    filter_upwards [eventually_ge_atTop t.val] with j hj
    exact le_trans (show t ≤ j.succPNat from (PNat.coe_le_coe _ _).mp
      (hj.trans (Nat.le_succ j))) (hR j)
  let u (j : ℕ) : ℝ := k j / ((R j).val : ℝ)
  have hu (j) : u j ∈ Set.Icc (32 : ℝ) ((L : ℝ) * 16) := by
    have hp := Nat.cast_pos (α := ℝ) |>.mpr (R j).pos
    unfold u
    constructor
    · rw [le_div_iff₀ hp]
      exact_mod_cast (show 32 * (R j).val ≤ k j by have := hk j; omega)
    · rw [div_le_iff₀ hp, mul_assoc]
      exact_mod_cast hl j
  obtain ⟨q, hq, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hu
  have hm := mirror_tendsto (Δ := Δ) (B := B) (h := k ∘ φ)
    (spinKernelLimit_of_conformal hν hS h 4) (hRt.comp hφ.tendsto_atTop) hlim hq.1 c
  have hq' : q ^ 3 * Real.sqrt (planePair K Δ B (polarization c) q (Real.sqrt 2)) ≤ D :=
    plane_upper_of_four hν hS h hc h4 B (polarization c) hq.1
  exact (lt_add_one D).not_ge
    ((ge_of_tendsto' hm (fun j => (ho (φ j)).le)).trans hq')

theorem template_mirror_bound (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : IsConformalStressTensor μ K Δ B G T)
    (c : Part) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ L : ℕ, ∀ᶠ R : ℕ+ in atTop, ∀ k : ℕ,
      2 * (16 * R.val) ≤ k → k ≤ L * (16 * R.val) →
        (k : ℝ) ^ 3 * mirror ν (template Δ B z R (polarization c)) k ≤ E :=
  template_mirror_bound_of_four hν hS h ht.conformal (ht.magnetization 4) B c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
