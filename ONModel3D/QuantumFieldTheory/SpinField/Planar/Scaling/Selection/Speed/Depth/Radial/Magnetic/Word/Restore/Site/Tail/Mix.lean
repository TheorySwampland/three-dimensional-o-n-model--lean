module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Tail.Replace
import Mathlib.Tactic.Ring

/-! Organize the descending replacement by the subset of bounded legs that
remain. The fixed smooth widths may be chosen separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open MeasureTheory Filter Finset
open Meet.Marker (word)
open scoped Classical Topology

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype I] [DecidableEq I] {Q F : I → ℕ → Ω → ℝ} {i : I}
    {S : Finset I} {t : I → ℕ} {n N : ℕ} {ε Y : ℝ}

def fixed (F : I → ℕ → Ω → ℝ) (S : Finset I) (t : I → ℕ) :=
  word (univ \ S) (fun i => F i (t i))

def moving (Q : I → ℕ → Ω → ℝ) (S : Finset I) (n : ℕ) :=
  word S (fun i => Q i n)

def mixed (μ : Measure Ω) (Q F : I → ℕ → Ω → ℝ) (S : Finset I) (t : I → ℕ) (n : ℕ) :=
  ∫ ω, fixed F S t ω * moving Q S n ω ∂μ

theorem mixed_empty (μ : Measure Ω) (Q F : I → ℕ → Ω → ℝ) (t : I → ℕ) (n : ℕ) :
    mixed μ Q F ∅ t n = ∫ ω, ∏ i, F i (t i) ω ∂μ := by
  simp [mixed,fixed,moving,word]

theorem mixed_all (μ : Measure Ω) (Q F : I → ℕ → Ω → ℝ) (t : I → ℕ) (n : ℕ) :
    mixed μ Q F univ t n = ∫ ω, ∏ i, Q i n ω ∂μ := by
  simp [mixed,fixed,moving,word]

omit [MeasurableSpace Ω] [Fintype I] in
theorem moving_insert (Q : I → ℕ → Ω → ℝ) (hi : i ∉ S) (n : ℕ) :
    moving Q (insert i S) n = Q i n * moving Q S n := by
  funext ω
  simp only [moving,word,prod_insert hi,Pi.mul_apply]

omit [MeasurableSpace Ω] in
theorem fixed_update (F : I → ℕ → Ω → ℝ) (hi : i ∉ S) (t : I → ℕ) (m : ℕ) :
    fixed F S (Function.update t i m) = F i m * fixed F (insert i S) t := by
  have he : univ \ S = insert i (univ \ insert i S) := by
    ext j
    by_cases hj : j = i
    · simp [hj,hi]
    simp [hj]
  funext ω
  rw [fixed,he,word,prod_insert (by simp),Function.update_self,Pi.mul_apply]
  refine congrArg (F i m ω * ·) (prod_congr rfl ?_)
  intro j hj
  rw [Function.update_of_ne (fun e => (mem_sdiff.mp hj).2 (mem_insert.mpr (.inl e)))]

def Step (μ : Measure Ω) (Q F : I → ℕ → Ω → ℝ) : Prop :=
  ∀ S : Finset I, ∀ i ∉ S, ∀ t : I → ℕ,
    Replaces μ (fixed F (insert i S) t) (Q i) (F i) (moving Q S)

theorem Step.change (h : Step μ Q F) (hi : i ∉ S) (t : I → ℕ)
    (N : ℕ) (he : 0 < ε) :
    ∃ m ≥ N, ∀ᶠ n in atTop,
      |mixed μ Q F (insert i S) t n - mixed μ Q F S (Function.update t i m) n| ≤ ε := by
  obtain ⟨m,hm,hs⟩ := h S i hi t N he
  refine ⟨m,hm,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  have heq : mixed μ Q F S (Function.update t i m) n =
      ∫ ω, fixed F (insert i S) t ω * (F i m ω * moving Q S n ω) ∂μ := by
    rw [mixed,fixed_update F hi]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]
    ring
  rw [heq,mixed,moving_insert Q hi]
  exact hs n hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
