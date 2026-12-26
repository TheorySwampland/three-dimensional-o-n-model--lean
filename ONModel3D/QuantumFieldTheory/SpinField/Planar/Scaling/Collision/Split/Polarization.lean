module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Polarization.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal

/-! The repeated-window limit gives every mixed collision limit in
drift/collision.md (1). Only nonnegative tests are used in the limits.
The signs from inclusion and exclusion occur in the finite outer sum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

open Critical Filter QFTInfra.Foundation Polarization
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {k : ℕ} {x y : Point 2} {b : ℝ}

/-- Each partial sum equals the number of its labels times a concentrating
window. The zero multiple covers the empty subset, including charge zero. -/
private theorem subset_window {f : Fin k → ℕ → RealTest} (hf : ∀ i, Concentrates (f i) x)
    (s : Finset (Fin k)) :
    ∃ F : ℕ → RealTest, Concentrates F x ∧ ∀ j, (∑ i ∈ s, f i j) = (s.card : ℝ) • F j := by
  rcases s.eq_empty_or_nonempty with hs|hs
  · subst s
    obtain ⟨F, hF⟩ := exists_concentrates x
    exact ⟨F, hF, by simp⟩
  let g := fun i : Fin s.card => f (s.equivFin.symm i).val
  have hg (i) : Concentrates (g i) x := hf _
  have hp := Finset.card_pos.mpr hs
  refine ⟨_, concentrates_meanWindow hp hg, fun j => ?_⟩
  rw [← reindex s (fun i => f i j), meanWindow,
    smul_inv_smul₀ (show (s.card : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne')]

private theorem repeated_complex (h : Input ν S z μ Δ) (hb : RepeatLimit μ k x y b)
    {f g : ℕ → RealTest} (hf : Concentrates f x) (hg : Concentrates g y) :
    Tendsto (fun j => moment μ (List.replicate k (f j)) (List.replicate k (g j)))
      atTop (𝓝 (b : ℂ)) := by
  refine (hb _ _ hf hg).ofReal.congr fun j => ?_
  exact (h.moment_real (List.forall_mem_replicate.mpr (.inr (hf.window j)))
    (List.forall_mem_replicate.mpr (.inr (hg.window j)))).symm

private theorem term_limit (h : Input ν S z μ Δ) (hb : RepeatLimit μ k x y b)
    {f g : Fin k → ℕ → RealTest} (hf : ∀ i, Concentrates (f i) x)
    (hg : ∀ i, Concentrates (g i) y) (s t : Finset (Fin k)) :
    Tendsto (fun j => coefficient s * starRingEnd ℂ (coefficient t) *
      moment μ (List.replicate k (∑ i ∈ sᶜ, f i j)) (List.replicate k (∑ i ∈ tᶜ, g i j)))
      atTop (𝓝 (coefficient s * (sᶜ.card : ℂ)^k *
        starRingEnd ℂ (coefficient t * (tᶜ.card : ℂ)^k) * (b : ℂ))) := by
  obtain ⟨F, hF, he⟩ := subset_window hf sᶜ
  obtain ⟨G, hG, hd⟩ := subset_window hg tᶜ
  simp only [he, hd, scale_repeat, Complex.ofReal_natCast, map_mul, map_pow,
    Complex.conj_natCast]
  rw [mul_mul_mul_comm (coefficient s) _ (starRingEnd ℂ (coefficient t)), mul_assoc]
  exact ((repeated_complex h hb hF hG).const_mul _).const_mul _

/-- Polarization in both sets of labels preserves the same complex
moment limit, with no condition on the relative widths of the windows. -/
theorem mixed (h : Input ν S z μ Δ) (hb : RepeatLimit μ k x y b) :
    MixedLimit μ k x y b := by
  intro f g hf hg
  have ht := tendsto_finsetSum Finset.univ fun s _ =>
    tendsto_finsetSum Finset.univ fun t _ => term_limit h hb hf hg s t
  have hn : (∑ s : Finset (Fin k), ∑ t : Finset (Fin k),
      coefficient s * (sᶜ.card : ℂ)^k * starRingEnd ℂ (coefficient t * (tᶜ.card : ℂ)^k) *
        (b : ℂ)) = b := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, normalized, map_one, one_mul]
  rw [hn] at ht
  exact ht.congr fun j => (moment_expand (hasProducts_limit h.limit)
    (fun i => f i j) (fun i => g i j)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
