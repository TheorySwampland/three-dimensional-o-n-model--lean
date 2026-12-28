module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Nested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Masked

/-! Removal of a magnetic coincidence band at fixed center distance.
For a sequence of center cutoffs one may choose the band separately
at each scale, retaining the same point-splitting functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

/-- First let the physical point splitting tend to zero. Then shrink the
magnetic coincidence band while the center exclusion is still fixed. -/
def SplitBand (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) {n : ℕ}
    (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) : Prop :=
  ∀ (j : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ r in atTop, ∀ᶠ h in 𝓝[>] 0,
    |∫ p : Point 2 × Config 2 n, magneticBand n j r (Fin.cons p.1 p.2) *
      splitDensity G Δ B f A h p| < ε

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {n : ℕ}
    {f : Fin n → SpinTest 2} {A : Point 2 → Tensor} {r : ℕ → ℕ}

theorem magneticBand_continuous (n j r : ℕ) : Continuous (magneticBand n j r) := by
  rw [magneticBand_eq_sub]
  exact (centerMask_smooth n j).continuous.sub (jointMask_smooth n j r).continuous

theorem split_mul_integrable {F : Point 2 × Config 2 n → ℝ} (hi : Integrable F)
    {m : Config 2 (n+1) → ℝ} (hm : Continuous m) (hb : ∀ v, m v ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun p : Point 2 × Config 2 n => m (Fin.cons p.1 p.2) * F p) :=
  hi.bdd_mul ((hm.comp (Insertion.continuous_cons n)).aestronglyMeasurable)
    (c := 1) (Eventually.of_forall fun _ =>
      (Real.norm_of_nonneg (hb _).1).trans_le (hb _).2)

/-- Add the second deletion with the sign of the integral kept intact. -/
theorem split_joint_tail_eq {F : Point 2 × Config 2 n → ℝ}
    (hi : Integrable F) (j s : ℕ) :
    (∫ p : Point 2 × Config 2 n, (1 - jointMask n j s (Fin.cons p.1 p.2)) * F p) =
      (∫ p : Point 2 × Config 2 n, (1 - centerMask n j (Fin.cons p.1 p.2)) * F p) +
      ∫ p : Point 2 × Config 2 n, magneticBand n j s (Fin.cons p.1 p.2) * F p := by
  have hc : Integrable (fun p : Point 2 × Config 2 n =>
      (1 - centerMask n j (Fin.cons p.1 p.2)) * F p) :=
    split_mul_integrable hi (m := fun v => 1 - centerMask n j v)
      (continuous_const.sub (centerMask_smooth n j).continuous) fun v =>
        ⟨sub_nonneg.mpr (centerMask_mem_Icc n j v).2, sub_le_self _ (centerMask_mem_Icc n j v).1⟩
  have hm := split_mul_integrable hi (magneticBand_continuous n j s) (magneticBand_mem_Icc n j s)
  rw [← integral_add hc hm]
  apply integral_congr_ae
  filter_upwards with p
  rw [magneticBand_eq_sub]
  ring

theorem SplitTail.joint (hc : SplitTail G Δ B f A (centerMask n))
    (hi : ∀ᶠ h in 𝓝[>] 0, Integrable (splitDensity G Δ B f A h))
    (hr : ∀ j : ℕ, ∀ᶠ h in 𝓝[>] 0, |∫ p : Point 2 × Config 2 n,
      magneticBand n j (r j) (Fin.cons p.1 p.2) * splitDensity G Δ B f A h p| <
        1 / ((j : ℝ) + 1)) :
    SplitTail G Δ B f A (fun j => jointMask n j (r j)) := by
  intro ε hε
  filter_upwards [hc (ε/2) (half_pos hε),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos hε)]
    with j hj hj'
  filter_upwards [hi, hj, hr j] with h hhi hh hh'
  rw [split_joint_tail_eq hhi]
  exact (abs_add_le _ _).trans_lt
    ((add_lt_add hh (hh'.trans_le hj')).trans_eq (add_halves ε))

/-- A single diagonal sequence realizes both deletions. No rate in the
point-splitting parameter is used. -/
theorem SplitBand.exists_joint (hb : SplitBand G Δ B f A)
    (hc : SplitTail G Δ B f A (centerMask n))
    (hi : ∀ᶠ h in 𝓝[>] 0, Integrable (splitDensity G Δ B f A h)) :
    ∃ r : ℕ → ℕ, (∀ j, j ≤ r j) ∧ CutsCollision (fun j => jointMask n j (r j)) ∧
      SplitTail G Δ B f A (fun j => jointMask n j (r j)) := by
  choose r hr ht using fun j : ℕ =>
    ((eventually_ge_atTop j).and (hb j (1 / ((j : ℝ) + 1)) (by positivity))).exists
  exact ⟨r, hr, jointMask_cuts n r, hc.joint hi ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
