module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Separated

/-! Multiplying the gains of disjoint slabs along a common normal. This is step 4 of the
Lean route in research/phase-diagram/work/deficit-mirror.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Ratio.Trace.Shift
open Source (Within Steep Cancels moved gain)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal}
  {a b c d : ℤ} {F G : SpinConfiguration N → ℝ} {A B : ℝ}

/-- Multiplication by `F` between the seminorms of the upper and lower faces of a slab. -/
structure SlabBound (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) (a b : ℤ)
    (F : SpinConfiguration N → ℝ) (A : ℝ) : Prop where
  order : a ≤ b
  above : Above n a F
  nonneg : 0 ≤ A
  bound : ∀ {Z}, Above n b Z → size ν n a (F * Z) ≤ A * size ν n b Z

theorem within_one : Within n a b (1 : SpinConfiguration N → ℝ) :=
  ⟨continuous_const, ∅, fun _ _ _ => rfl, fun _ hx => absurd hx (notMem_empty _)⟩

theorem size_one (ν : ProbabilityMeasure (SpinConfiguration N)) (n : Normal) (a : ℤ) :
    size ν n a 1 = 1 := by simp [size, form]

namespace SlabBound

theorem of_within (hr : IsReflectionPositiveState ν.toMeasure) (hab : a ≤ b)
    (hF : Within n a b F) (hA : ∀ σ, |F σ| ≤ A) : SlabBound ν n a b F A :=
  ⟨hab, hF.above, (abs_nonneg _).trans (hA ν.toMeasure.nonempty_of_neZero.some),
    fun hZ => Source.size_mul hr hab hF hA hZ⟩

theorem one (hr : IsReflectionPositiveState ν.toMeasure) (hab : a ≤ b) :
    SlabBound ν n a b 1 1 := of_within hr hab within_one fun σ => by simp

theorem of_moved {s k g : ℕ} {γ : Site → ℝ} {m : ℝ}
    (hr : IsReflectionPositiveState ν.toMeasure) (hn : Steep ν n) (hab : a ≤ b)
    (hF : Within n a b F) (hA : ∀ σ, |F σ| ≤ A) (hγ : Cancels s k m γ)
    (hk : 0 < k) (hg : gain * s ≤ g) (hg' : 0 < g) :
    SlabBound ν n (a - g) (b + g) (moved s γ F) (m * (gain * s / g) ^ k * A) := by
  have hs : 2654208 * s ≤ g := by unfold gain at hg; exact_mod_cast hg
  have hA₀ := (abs_nonneg _).trans (hA ν.toMeasure.nonempty_of_neZero.some)
  have hm : 0 ≤ m := (sum_nonneg fun _ _ => abs_nonneg _).trans hγ.mass
  exact ⟨by omega, (Source.above_moved hn hF.above).mono (by omega), by unfold gain; positivity,
    fun hZ => Source.moved_size hr hn hab hF hA hZ hγ hk hg hg'⟩

theorem mul (hF : SlabBound ν n a b F A) (hG : SlabBound ν n b c G B) :
    SlabBound ν n a c (F * G) (A * B) := by
  refine ⟨hF.order.trans hG.order, Source.above_mul hF.above (hG.above.mono hF.order),
    mul_nonneg hF.nonneg hG.nonneg, fun {Z} hZ => ?_⟩
  rw [mul_assoc, mul_assoc]
  exact (hF.bound (Source.above_mul hG.above (hZ.mono hG.order))).trans
    (mul_le_mul_of_nonneg_left (hG.bound hZ) hF.nonneg)

theorem extend (h : SlabBound ν n a b F A) (hr : IsReflectionPositiveState ν.toMeasure)
    (ha : c ≤ a) (hb : b ≤ d) : SlabBound ν n c d F A := by
  simpa using ((one hr ha).mul h).mul (one hr hb)

theorem integral_le (h : SlabBound ν n a b F A) (hr : IsReflectionPositiveState ν.toMeasure) :
    |∫ σ, F σ ∂ν.toMeasure| ≤ A := by
  have h₁ := h.bound (within_one (b := b)).above
  have h₂ := form_le hr h.above (within_one (b := a)).above
  rw [mul_one, size_one, mul_one] at h₁
  rw [size_one, mul_one] at h₂
  simpa only [form, Pi.one_apply, mul_one] using h₂.trans h₁

/-- Order the slabs by midpoint. Their interiors are disjoint and their boundaries may touch. -/
theorem prod {ι : Type*} {s : Finset ι} {u v : ι → ℤ}
    {X : ι → SpinConfiguration N → ℝ} {C : ι → ℝ}
    (hr : IsReflectionPositiveState ν.toMeasure) (hab : a ≤ b)
    (hX : ∀ i ∈ s, SlabBound ν n (u i) (v i) (X i) (C i))
    (hs : ∀ i ∈ s, a ≤ u i ∧ v i ≤ b)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≤ u j ∨ v j ≤ u i) :
    SlabBound ν n a b (∏ i ∈ s, X i) (∏ i ∈ s, C i) := by
  classical
  induction s using Finset.strongInduction generalizing a with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | he
    · simpa using one (n := n) hr hab
    obtain ⟨i, hi, hm⟩ := exists_min_image s (fun i => u i + v i) he
    have h₀ := (hX i hi).order
    have h₁ := ih (s.erase i) (erase_ssubset hi) (hs i hi).2
      (fun j hj => hX j (mem_of_mem_erase hj)) (fun j hj => ?_)
      (fun j hj k hk => hd j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
    · rw [← mul_prod_erase _ _ hi, ← mul_prod_erase s C hi]
      exact ((hX i hi).extend hr (hs i hi).1 le_rfl).mul h₁
    · obtain ⟨hne, hj⟩ := mem_erase.1 hj
      refine ⟨?_, (hs j hj).2⟩
      have h₂ := (hX j hj).order
      have h₃ := hm j hj
      rcases hd i hi j hj hne.symm with h | h
      · exact h
      · omega

end SlabBound

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
