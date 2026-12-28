module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Window

/-! A single family of strong distance estimates controls the real report moments and potential variations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare

open Filter Real Meet Residue.Sheet Asymptotics
open scoped Topology
open Green Trajectory Clipping

variable {ι X E V : Type*} [NormedAddCommGroup X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] {l : Filter ι}
    {w a : ι → ℝ} {y : ι → ℤ → X} {m : ℕ}
    {T : ι → ℤ → Tower E} {b : ℕ → ℕ → ℝ} {v : ι → ℤ → V}

def length (y : ι → ℤ → X) (w : ι → ℝ) (m : ℕ) (L : ℝ) (n : ι) :=
  L * window (scale (fun s => y s 0) w m) n

def Tests (l : Filter ι) (y : ι → ℤ → X) (w : ι → ℝ) (m : ℕ)
    (T : ι → ℤ → Tower E) (b : ℕ → ℕ → ℝ) (v : ι → ℤ → V) : Prop :=
  ∀ L > (0:ℝ), ∀ k : ℕ, 2 ≤ k → ∃ (u d : ι → ℤ → ℝ),
    Cost l w (length y w m L) u ∧ Recovers l (length y w m L) y u d m ∧
    ∀ᶠ s in l, ∀ j : ℤ, (j.natAbs:ℝ) ≤ length y w m L s →
      ‖v s j‖ ≤ d s j ∧ ∀ n, ((T s j).law (n+1)).moment k ≤ (b k n * d s j)^k

theorem Tests.reports (h : Tests l y w m T b v) (hw : ∀ᶠ n in l, 0 ≤ w n) :
    Reports l (scale (fun s => y s 0) w m) T b := by
  intro L hL k hk
  obtain ⟨_,d,hc,hd,he⟩ := h L hL k hk
  refine ⟨d,hd.envelope hc hw,?_⟩
  filter_upwards [he] with s hs j hj
  exact ⟨(norm_nonneg _).trans (hs j hj).1,(hs j hj).2⟩

theorem Tests.input (h : Tests l y w m T b v) (hw : ∀ᶠ n in l, 0 ≤ w n)
    (ha : PositiveScale l (scale (fun s => y s 0) w m))
    (i : Position l (scale (fun s => y s 0) w m)) :
    Input l (scale (fun s => y s 0) w m) (fun s => v s (i.val s)) := by
  obtain ⟨L,hL,hi⟩ := i.size
  have hm : ∀ᶠ s in l, ((i.val s).natAbs:ℝ) ≤ length y w m (L+1) s := by
    filter_upwards [hi,ha.large] with s hs hu
    exact hs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (zero_le_one.trans hu))
  obtain ⟨_,_,hc,hd,he⟩ := h (L+1) (by positivity) 2 le_rfl
  apply input_of_envelope ha (show 0 ≤ L+1 by positivity)
  intro δ hδ
  obtain ⟨C,hC,ht⟩ := hd.envelope hc hw δ hδ
  apply IsBigO.of_bound C
  filter_upwards [he,hm,ht,ha.pos] with s hs hj hu ha'
  rw [Real.norm_of_nonneg (mul_nonneg ha'.le (exp_pos _).le),← mul_assoc]
  exact ((hs _ hj).1.trans (hu _ hj)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj hδ.le))
      (mul_nonneg hC.le ha'.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare
end
